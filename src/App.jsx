import { useState, useCallback, useEffect, useRef, Component } from "react";

// ============================================================
// CORE ENGINE
// ============================================================

const RANKS = ['2','3','4','5','6','7','8','9','10','J','Q','K','A'];
const RANK_VALUES = {'2':2,'3':3,'4':4,'5':5,'6':6,'7':7,'8':8,'9':9,'10':10,'J':10,'Q':10,'K':10,'A':11};

// SAFETY: only accept valid known ranks; unknown cards are silently dropped
function isValidRank(r) { return typeof r === 'string' && RANK_VALUES[r] !== undefined; }

function buildShoe(numDecks) {
  const n = Math.max(1, Math.min(8, Math.floor(numDecks) || 1));
  const shoe = {};
  RANKS.forEach(r => { shoe[r] = n * 4; });
  return shoe;
}

function shoeTotal(shoe) {
  if (!shoe || typeof shoe !== 'object') return 0;
  return Object.values(shoe).reduce((a, b) => a + (Number(b) || 0), 0);
}

function handValue(cards) {
  if (!Array.isArray(cards) || cards.length === 0) return 0;
  let total = 0, aces = 0;
  for (const c of cards) {
    if (!isValidRank(c)) continue; // SAFETY: skip unknown ranks
    total += RANK_VALUES[c];
    if (c === 'A') aces++;
  }
  while (total > 21 && aces > 0) { total -= 10; aces--; }
  return total;
}

function isSoft(cards) {
  if (!Array.isArray(cards) || cards.length === 0) return false;
  let total = 0, aces = 0;
  for (const c of cards) {
    if (!isValidRank(c)) continue;
    total += RANK_VALUES[c];
    if (c === 'A') aces++;
  }
  return aces > 0 && total <= 21;
}

function isBust(cards) { return handValue(cards) > 21; }

function isBlackjack(cards) {
  return Array.isArray(cards) && cards.length === 2 && handValue(cards) === 21;
}

function isPair(cards) {
  if (!Array.isArray(cards) || cards.length !== 2) return false;
  if (!isValidRank(cards[0]) || !isValidRank(cards[1])) return false;
  const v = c => (RANK_VALUES[c] === 10 ? 10 : RANK_VALUES[c]);
  return v(cards[0]) === v(cards[1]);
}

// Exact recursive dealer distribution
function dealerDistribution(upcard, shoe, hitSoft17) {
  // SAFETY: guard invalid upcard
  if (!isValidRank(upcard) || !shoe) {
    return { 17:0, 18:0, 19:0, 20:0, 21:0, bust:0, bj:0 };
  }

  const results = { 17:0, 18:0, 19:0, 20:0, 21:0, bust:0, bj:0 };

  function recurse(cards, prob) {
    if (prob < 1e-12) return; // SAFETY: prune negligible branches
    const val = handValue(cards);
    const soft = isSoft(cards);

    if (cards.length === 2 && val === 21) { results.bj += prob; return; }
    if (val > 21) { results.bust += prob; return; }
    if (val > 17) { results[val] += prob; return; }
    if (val === 17 && (!soft || !hitSoft17)) { results[17] += prob; return; }

    const total = shoeTotal(shoe);
    // SAFETY: empty shoe mid-draw → treat as bust if val < 17, else stand
    if (total === 0) {
      if (val >= 17) results[val] += prob;
      else results.bust += prob;
      return;
    }

    RANKS.forEach(rank => {
      const count = shoe[rank] || 0;
      if (count === 0) return;
      const p = count / total;
      const newShoe = { ...shoe, [rank]: count - 1 };
      recurse([...cards, rank], prob * p);
    });
  }

  recurse([upcard], 1.0);
  return results;
}

function evStand(playerValue, dealerDist, bjPays, isPlayerBJ = false) {
  if (!dealerDist) return 0;
  let ev = 0;
  const { 17:d17=0, 18:d18=0, 19:d19=0, 20:d20=0, 21:d21=0, bust:dBust=0, bj:dBJ=0 } = dealerDist;

  if (isPlayerBJ) {
    ev += (1 - dBJ) * (bjPays || 1.5);
    return ev; // dBJ * 0 is a no-op
  }

  const pv = playerValue;
  ev += dBust * 1;
  [[17,d17],[18,d18],[19,d19],[20,d20],[21,d21]].forEach(([dv, dp]) => {
    if (pv > dv) ev += dp * 1;
    else if (pv < dv) ev += dp * -1;
    // pv === dv → push, +0
  });
  ev += dBJ * -1;
  return ev;
}

function bestEVForHand(cards, upcard, shoe, hitSoft17, bjPays, depth = 0) {
  if (!Array.isArray(cards) || cards.length === 0) return 0;
  const val = handValue(cards);
  if (val > 21) return -1;
  if (val === 21) return evStand(21, dealerDistribution(upcard, shoe, hitSoft17), bjPays);

  const standEV = evStand(val, dealerDistribution(upcard, shoe, hitSoft17), bjPays);
  if (depth >= 6 || val >= 17) return standEV;

  const total = shoeTotal(shoe);
  if (total === 0) return standEV; // SAFETY: can't hit, stand

  let hitEV = 0;
  RANKS.forEach(rank => {
    const cnt = shoe[rank] || 0;
    if (cnt === 0) return;
    const p = cnt / total;
    const newShoe = { ...shoe, [rank]: cnt - 1 };
    const newVal = handValue([...cards, rank]);
    hitEV += p * (newVal > 21 ? -1 : bestEVForHand([...cards, rank], upcard, newShoe, hitSoft17, bjPays, depth + 1));
  });

  return Math.max(standEV, hitEV);
}

// Build a shoe from the deck count, then remove every card that has been seen.
// Used by the interactive split player, where the "seen" set already contains the
// split base cards (they live inside the split hands, not in playerCards).
function buildShoeFromSeen(rules, seenCards) {
  const base = buildShoe((rules && rules.numDecks) || 1);
  if (Array.isArray(seenCards)) {
    seenCards.forEach(c => { if (isValidRank(c) && base[c] > 0) base[c]--; });
  }
  return base;
}

// Aggregate EV of splitting a pair, expressed per unit of the original bet (covers
// both resulting hands). `shoe` must already have BOTH pair cards removed — i.e. the
// same shoe state computeAllEVs works with. By symmetry both split hands have the same
// expected value, so we evaluate one hand fully and scale by 2.
function computeSplitEV(splitCard, upcard, shoe, rules) {
  if (!isValidRank(splitCard) || !isValidRank(upcard) || !shoe) return undefined;
  const { hitSoft17 = true, bjPays = 1.5, doubleAfterSplit = true } = rules || {};
  const isAceSplit = splitCard === 'A';

  // Remove the one copy of splitCard that becomes the base card of the hand we evaluate.
  const shoeAfterFirstCard = { ...shoe, [splitCard]: Math.max(0, (shoe[splitCard] || 0) - 1) };
  const total = shoeTotal(shoeAfterFirstCard);
  if (total === 0) return undefined; // SAFETY: can't deal the post-split card

  let splitEV = 0;
  RANKS.forEach(rank => {
    const cnt = shoeAfterFirstCard[rank] || 0;
    if (cnt === 0) return;
    const p = cnt / total;
    const hand = [splitCard, rank];
    const handVal = handValue(hand);
    const shoe1 = { ...shoeAfterFirstCard, [rank]: cnt - 1 };
    let handEV;
    if (isAceSplit) {
      // Standard rules: split aces receive exactly one card each, no further action.
      handEV = evStand(handVal, dealerDistribution(upcard, shoe1, hitSoft17), bjPays);
    } else if (doubleAfterSplit && handVal >= 9 && handVal <= 11) {
      // DAS allowed: choose the best of full play vs an immediate double.
      const dasDoubleEV = (() => {
        const dasTotal = shoeTotal(shoe1);
        if (dasTotal === 0) return -Infinity;
        let dev = 0;
        RANKS.forEach(r2 => {
          const c2 = shoe1[r2] || 0;
          if (c2 === 0) return;
          const p2 = c2 / dasTotal;
          const dv = handValue([...hand, r2]);
          const s2 = { ...shoe1, [r2]: c2 - 1 };
          dev += p2 * (dv > 21 ? -2 : 2 * evStand(dv, dealerDistribution(upcard, s2, hitSoft17), bjPays));
        });
        return dev;
      })();
      const playEV = bestEVForHand(hand, upcard, shoe1, hitSoft17, bjPays, 0);
      handEV = Math.max(playEV, dasDoubleEV);
    } else {
      handEV = bestEVForHand(hand, upcard, shoe1, hitSoft17, bjPays, 0);
    }
    splitEV += p * 2 * handEV;
  });
  return splitEV;
}

// Per-action EVs for ONE hand after a split has actually been dealt. EVs are per unit
// bet on this single hand. Differences from a normal hand:
//   • a 2-card 21 here is an ordinary 21, NOT a blackjack (pays 1:1, not bjPays)
//   • split aces take exactly one card — no hit/double/re-split
//   • double is only offered when the Double-After-Split rule is on
//   • re-split is offered when the dealt hand is itself a pair
// No surrender or insurance after a split.
function computeSplitHandEVs(handCards, upcard, shoe, rules, opts = {}) {
  if (!Array.isArray(handCards) || handCards.length < 2) throw new Error('Split hand needs 2 cards');
  if (!isValidRank(upcard)) throw new Error('Invalid upcard');
  if (!shoe || typeof shoe !== 'object') throw new Error('Invalid shoe');

  const { hitSoft17 = true, bjPays = 1.5, doubleAfterSplit = true } = rules || {};
  const { isAceSplit = false } = opts;
  const dealerDist = dealerDistribution(upcard, shoe, hitSoft17);
  const pv = handValue(handCards);
  const pair = isPair(handCards);

  // Busted hand: the only "action" is the forced loss of one unit.
  if (pv > 21) return { stand: -1, optimal: 'stand', optimalEV: -1, dealerDist };

  const ev = {};

  // STAND — always available. Post-split 21 is a plain 21 (isPlayerBJ = false).
  ev.stand = evStand(pv, dealerDist, bjPays, false);

  // Split aces are frozen after their single card; only standing remains.
  if (!isAceSplit && pv < 21) {
    const total = shoeTotal(shoe);
    if (total > 0) { // SAFETY: only draw if the shoe has cards
      // HIT — one card then optimal continuation
      let hitEV = 0;
      RANKS.forEach(rank => {
        const cnt = shoe[rank] || 0;
        if (cnt === 0) return;
        const p = cnt / total;
        const newCards = [...handCards, rank];
        const newVal = handValue(newCards);
        const newShoe = { ...shoe, [rank]: cnt - 1 };
        hitEV += p * (newVal > 21 ? -1 : bestEVForHand(newCards, upcard, newShoe, hitSoft17, bjPays, 1));
      });
      ev.hit = hitEV;

      // DOUBLE — first two cards only, and only if DAS is allowed
      if (handCards.length === 2 && doubleAfterSplit) {
        let doubleEV = 0;
        RANKS.forEach(rank => {
          const cnt = shoe[rank] || 0;
          if (cnt === 0) return;
          const p = cnt / total;
          const newVal = handValue([...handCards, rank]);
          const newShoe = { ...shoe, [rank]: cnt - 1 };
          doubleEV += p * (newVal > 21 ? -2 : 2 * evStand(newVal, dealerDistribution(upcard, newShoe, hitSoft17), bjPays));
        });
        ev.double = doubleEV;
      }

      // RE-SPLIT — when the dealt hand is itself a pair. `shoe` already has both of
      // this hand's cards removed, which is exactly what computeSplitEV expects.
      if (pair && handCards.length === 2) {
        const reSplitEV = computeSplitEV(handCards[0], upcard, shoe, rules);
        if (reSplitEV !== undefined) ev.split = reSplitEV;
      }
    }
  }

  const actionKeys = ['stand', 'hit', 'double', 'split'];
  const available = actionKeys.filter(k => ev[k] !== undefined && isFinite(ev[k]));
  const optimal = available.reduce((best, k) => ev[k] > ev[best] ? k : best, available[0]);

  return { ...ev, optimal, optimalEV: ev[optimal], dealerDist };
}

function computeAllEVs(playerCards, upcard, shoe, rules) {
  // SAFETY: validate all inputs before computing
  if (!Array.isArray(playerCards) || playerCards.length < 2) throw new Error('Need at least 2 player cards');
  if (!isValidRank(upcard)) throw new Error('Invalid upcard');
  if (!shoe || typeof shoe !== 'object') throw new Error('Invalid shoe');

  const { hitSoft17 = true, surrenderAllowed = true, bjPays = 1.5, numDecks = 6 } = rules || {};
  const dealerDist = dealerDistribution(upcard, shoe, hitSoft17);

  const pv = handValue(playerCards);
  const pair = isPair(playerCards);
  const playerBJ = isBlackjack(playerCards);

  const evResults = {};

  // STAND — always available
  evResults.stand = evStand(pv, dealerDist, bjPays, playerBJ);

  // HIT
  if (pv < 21 && !playerBJ) {
    const total = shoeTotal(shoe);
    if (total > 0) { // SAFETY: only compute if shoe has cards
      let hitEV = 0;
      RANKS.forEach(rank => {
        const cnt = shoe[rank] || 0;
        if (cnt === 0) return;
        const p = cnt / total;
        const newCards = [...playerCards, rank];
        const newVal = handValue(newCards);
        const newShoe = { ...shoe, [rank]: cnt - 1 };
        hitEV += p * (newVal > 21 ? -1 : bestEVForHand(newCards, upcard, newShoe, hitSoft17, bjPays, 1));
      });
      evResults.hit = hitEV;
    }
    // If shoe empty, hit is impossible — don't offer it
  }

  // DOUBLE DOWN
  if (playerCards.length === 2 && pv < 21 && !playerBJ) {
    const total = shoeTotal(shoe);
    if (total > 0) { // SAFETY
      let doubleEV = 0;
      RANKS.forEach(rank => {
        const cnt = shoe[rank] || 0;
        if (cnt === 0) return;
        const p = cnt / total;
        const newVal = handValue([...playerCards, rank]);
        const newShoe = { ...shoe, [rank]: cnt - 1 };
        doubleEV += p * (newVal > 21 ? -2 : 2 * evStand(newVal, dealerDistribution(upcard, newShoe, hitSoft17), bjPays));
      });
      evResults.double = doubleEV;
    }
  }

  // SPLIT — delegated to computeSplitEV. The shoe passed in already has both pair cards
  // removed (they're in playerCards), which is exactly what computeSplitEV expects.
  if (pair && playerCards.length === 2) {
    const splitEV = computeSplitEV(playerCards[0], upcard, shoe, rules);
    if (splitEV !== undefined) evResults.split = splitEV;
  }

  // SURRENDER
  if (surrenderAllowed && playerCards.length === 2 && !playerBJ) {
    evResults.surrender = -0.5;
  }

  // INSURANCE — SAFETY: guard division by zero on empty shoe
  if (upcard === 'A' && playerCards.length === 2) {
    const total = shoeTotal(shoe);
    if (total > 0) {
      const tenCount = (shoe['10']||0) + (shoe['J']||0) + (shoe['Q']||0) + (shoe['K']||0);
      const pTen = tenCount / total;
      evResults.insurance = pTen * 0.5 + (1 - pTen) * -0.5;
    }
  }

  // SAFETY: guard reduce on empty available array — stand is always set, so this can't
  // actually be empty, but defend anyway
  const actionKeys = ['stand','hit','double','split','surrender','insurance'];
  const available = actionKeys.filter(k => evResults[k] !== undefined);
  if (available.length === 0) {
    return { stand: 0, optimal: 'stand', optimalEV: 0, trueCount: 0, deckPenetration: 0 };
  }
  const optimal = available.reduce((best, k) => evResults[k] > evResults[best] ? k : best, available[0]);

  return {
    ...evResults,
    optimal,
    optimalEV: evResults[optimal],
    dealerDist,
    trueCount: computeTrueCount(shoe, numDecks),
    deckPenetration: Math.min(100, Math.max(0, (1 - shoeTotal(shoe) / (numDecks * 52)) * 100)),
  };
}

// Hi-Lo running count, true count, and decks remaining for the live shoe.
// Running count = (low cards 2-6 seen) − (high cards 10-A seen); true count divides
// by decks remaining. A card is "seen" when it's missing from the full shoe.
function computeCounts(shoe, numDecks) {
  if (!shoe) return { running: 0, trueCount: 0, decksRemaining: 0 };
  const remaining = shoeTotal(shoe);
  const decksRemaining = remaining / 52;
  let rc = 0;
  ['2','3','4','5','6'].forEach(r => { rc += (numDecks * 4 - (shoe[r] || 0)); });
  ['10','J','Q','K','A'].forEach(r => { rc -= (numDecks * 4 - (shoe[r] || 0)); });
  // SAFETY: avoid division by zero on an empty shoe
  const trueCount = decksRemaining > 0 ? rc / decksRemaining : 0;
  return { running: rc, trueCount, decksRemaining };
}

function computeTrueCount(shoe, numDecks) {
  return computeCounts(shoe, numDecks).trueCount;
}

function basicStrategyAction(playerCards, upcard, surrenderAllowed = true) {
  // SAFETY: guard null/invalid inputs
  if (!Array.isArray(playerCards) || playerCards.length < 2) return 'Hit';
  if (!isValidRank(upcard)) return 'Hit';

  const pv = handValue(playerCards);
  const soft = isSoft(playerCards);
  const pair = isPair(playerCards);
  const uv = RANK_VALUES[upcard]; // safe because isValidRank checked above

  if (pair) {
    const pairRank = playerCards[0];
    if (!isValidRank(pairRank)) return 'Hit';
    if (pairRank === 'A') return 'Split';
    if (RANK_VALUES[pairRank] === 10) return 'Stand';
    if (pairRank === '9') return (uv === 7 || uv >= 10) ? 'Stand' : 'Split';
    if (pairRank === '8') return (surrenderAllowed && uv >= 10) ? 'Surrender' : 'Split';
    if (pairRank === '7') return uv <= 7 ? 'Split' : 'Hit';
    if (pairRank === '6') return uv <= 6 ? 'Split' : 'Hit';
    if (pairRank === '5') return uv <= 9 ? 'Double' : 'Hit';
    if (pairRank === '4') return (uv === 5 || uv === 6) ? 'Split' : 'Hit';
    if (pairRank === '3' || pairRank === '2') return uv <= 7 ? 'Split' : 'Hit';
  }

  if (soft) {
    if (pv >= 20) return 'Stand';
    if (pv === 19) return uv === 6 ? 'Double' : 'Stand';
    // Soft 18: Double vs 3-6, Stand vs 2/7/8, Hit vs 9/10/A
    if (pv === 18) return (uv >= 9 || uv === 11) ? 'Hit' : (uv >= 3 && uv <= 6) ? 'Double' : 'Stand';
    if (pv === 17) return (uv >= 3 && uv <= 6) ? 'Double' : 'Hit';
    if (pv === 16 || pv === 15) return (uv >= 4 && uv <= 6) ? 'Double' : 'Hit';
    if (pv === 14 || pv === 13) return (uv >= 5 && uv <= 6) ? 'Double' : 'Hit';
    return 'Hit';
  }

  // Hard totals — check surrender first (only on initial 2-card hand)
  if (surrenderAllowed && playerCards.length === 2) {
    if (pv === 16 && uv >= 9) return 'Surrender';           // 16 vs 9/10/A
    if (pv === 15 && (uv === 10 || uv === 11)) return 'Surrender'; // 15 vs 10/A
    if (pv === 17 && uv === 11) return 'Surrender';          // 17 vs A (H17 edge case)
  }

  if (pv >= 17) return 'Stand';
  if (pv >= 13) return uv <= 6 ? 'Stand' : 'Hit';
  if (pv === 12) return (uv >= 4 && uv <= 6) ? 'Stand' : 'Hit';
  if (pv === 11) return uv !== 11 ? 'Double' : 'Hit';
  if (pv === 10) return uv <= 9 ? 'Double' : 'Hit';
  if (pv === 9) return (uv >= 3 && uv <= 6) ? 'Double' : 'Hit';
  return 'Hit';
}

// ============================================================
// ERROR BOUNDARY — catches any render-time exception
// ============================================================
class ErrorBoundary extends Component {
  constructor(props) { super(props); this.state = { error: null }; }
  static getDerivedStateFromError(e) { return { error: e }; }
  componentDidCatch(e, info) { console.error('Simulator render error:', e, info); }
  render() {
    if (this.state.error) {
      return (
        <div style={{ padding: '40px', textAlign: 'center', fontFamily: "'Courier Prime',monospace", color: '#f87171', background: '#070f07', minHeight: '100vh' }}>
          <div style={{ fontSize: '32px', marginBottom: '16px' }}>♠</div>
          <div style={{ fontSize: '14px', marginBottom: '12px' }}>Something went wrong in the renderer.</div>
          <div style={{ fontSize: '11px', color: '#4a7a4a', marginBottom: '20px' }}>{this.state.error.message}</div>
          <button onClick={() => this.setState({ error: null })}
            style={{ background: '#1a3a1a', border: '1px solid #4a7a4a', color: '#c8e6c8', padding: '8px 20px', borderRadius: '6px', cursor: 'pointer', fontFamily: "'Courier Prime',monospace" }}>
            Reset
          </button>
        </div>
      );
    }
    return this.props.children;
  }
}

// ============================================================
// UI COMPONENTS
// ============================================================

const CARD_SUITS = ['♠','♥','♦','♣'];

function CardChip({ rank, onRemove, small }) {
  if (!isValidRank(rank)) return null; // SAFETY: don't render invalid chips
  return (
    <span onClick={onRemove} style={{
      display: 'inline-flex', alignItems: 'center', gap: '3px',
      background: rank === 'A' ? '#c8a96e' : '#1a2a1a',
      border: `1px solid ${rank === 'A' ? '#f0c040' : '#4a7a4a'}`,
      borderRadius: '6px',
      padding: small ? '2px 7px' : '4px 12px',
      fontSize: small ? '11px' : '14px',
      fontFamily: "'Courier Prime', monospace",
      color: rank === 'A' ? '#0d0d0d' : '#b8e0b8',
      cursor: onRemove ? 'pointer' : 'default',
      fontWeight: '700', letterSpacing: '0.5px', transition: 'all 0.15s',
    }} title={onRemove ? "Click to remove" : ""}>
      {rank}
      {onRemove && <span style={{ opacity: 0.5, fontSize: '10px' }}>✕</span>}
    </span>
  );
}

function EVBar({ label, value, optimal, color }) {
  // SAFETY: guard NaN/undefined values
  const safeValue = isFinite(value) ? value : 0;
  const pct = Math.min(100, Math.max(0, ((safeValue + 1) / 2) * 100));
  return (
    <div style={{ marginBottom: '10px' }}>
      <div style={{ display: 'flex', justifyContent: 'space-between', marginBottom: '4px' }}>
        <span style={{
          fontSize: '11px', fontFamily: "'Courier Prime',monospace",
          color: optimal ? '#f0c040' : '#7aaa7a',
          fontWeight: optimal ? '700' : '400',
          textTransform: 'uppercase', letterSpacing: '1px',
          display: 'flex', alignItems: 'center', gap: '6px'
        }}>
          {optimal && <span style={{ color: '#f0c040' }}>★</span>}
          {label}
        </span>
        <span style={{
          fontSize: '13px', fontFamily: "'Courier Prime',monospace",
          color: safeValue > 0 ? '#4ade80' : safeValue < -0.3 ? '#f87171' : '#fbbf24',
          fontWeight: '700'
        }}>
          {safeValue > 0 ? '+' : ''}{(safeValue * 100).toFixed(2)}%
        </span>
      </div>
      <div style={{ height: '6px', background: '#0d1a0d', borderRadius: '3px', overflow: 'hidden', border: '1px solid #1a3a1a' }}>
        <div style={{
          height: '100%', width: `${pct}%`,
          background: optimal ? 'linear-gradient(90deg, #f0c040, #ffd700)' : `linear-gradient(90deg, ${color}88, ${color})`,
          borderRadius: '3px',
          transition: 'width 0.5s cubic-bezier(0.4,0,0.2,1)',
          boxShadow: optimal ? '0 0 8px #f0c04066' : 'none'
        }} />
      </div>
    </div>
  );
}

const ACTION_COLORS = {
  stand: '#60a5fa', hit: '#4ade80', double: '#f0c040',
  split: '#c084fc', surrender: '#f87171', insurance: '#fb923c'
};

function SimulatorApp() {
  const [rules, setRules] = useState({
    numDecks: 6, hitSoft17: true, doubleAfterSplit: true,
    surrenderAllowed: true, bjPays: 1.5,
  });
  const [playerCards, setPlayerCards] = useState([]);
  const [dealerCards, setDealerCards] = useState([]);
  const [removedCards, setRemovedCards] = useState([]);
  const [results, setResults] = useState(null);
  const [isCalculating, setIsCalculating] = useState(false);
  const [calcError, setCalcError] = useState(null);
  const [activeTab, setActiveTab] = useState('simulator');
  // Interactive split play-out. `null` when inactive; otherwise [[handA cards],[handB cards]].
  const [splitHands, setSplitHands] = useState(null);
  const [activeHand, setActiveHand] = useState(0);

  const dealerUpcard = dealerCards[0] || null;
  const optimalIsStand = results && results.optimal === 'stand';

  // Stable ref — always current, never stale
  const stateRef = useRef({});
  stateRef.current = { playerCards, dealerCards, dealerUpcard, removedCards, rules };

  const getShoe = useCallback(() => {
    const { playerCards: pc, dealerCards: dc, removedCards: rc, rules: r } = stateRef.current;
    const base = buildShoe(r.numDecks);
    const s = { ...base };
    [...pc, ...dc, ...rc].forEach(c => {
      if (isValidRank(c) && s[c] > 0) s[c]--;
    });
    return s;
  }, []); // reads from ref — never stale

  useEffect(() => {
    const { playerCards: pc, dealerUpcard: upcard, rules: r } = stateRef.current;
    if (pc.length < 2 || !upcard) {
      setResults(null);
      setCalcError(null);
      return;
    }
    setIsCalculating(true);
    setCalcError(null);
    const timer = setTimeout(() => {
      try {
        const s = getShoe();
        const res = computeAllEVs(pc, upcard, s, r);
        // SAFETY: validate result before setting
        if (res && typeof res.optimal === 'string') {
          setResults(res);
        } else {
          setCalcError('Calculation returned unexpected result.');
        }
      } catch (e) {
        console.error('EV calculation error:', e);
        setCalcError(e.message || 'Calculation failed.');
        setResults(null);
      }
      setIsCalculating(false);
    }, 30);
    return () => clearTimeout(timer);
  }, [playerCards, dealerCards, dealerUpcard, removedCards, rules, getShoe]);

  // Changing the player's pair invalidates an in-progress split play-out. SplitPlay reads
  // the rules / dealer / seen cards live, so only the player hand needs to force an exit.
  const exitSplit = useCallback(() => { setSplitHands(null); setActiveHand(0); }, []);
  const clearPlayer = useCallback(() => { setPlayerCards([]); exitSplit(); }, [exitSplit]);
  const removePlayerCard = useCallback((i) => { setPlayerCards(p => p.filter((_, j) => j !== i)); exitSplit(); }, [exitSplit]);

  const addCard = useCallback((to, rank) => {
    if (!isValidRank(rank)) return; // SAFETY: reject invalid ranks
    if (to === 'player') { setPlayerCards(p => p.length < 8 ? [...p, rank] : p); exitSplit(); }
    else if (to === 'dealer') setDealerCards(p => [...p, rank]);
    else if (to === 'removed') setRemovedCards(p => [...p, rank]);
  }, [exitSplit]);

  const resetAll = useCallback(() => {
    setPlayerCards([]);
    setDealerCards([]);
    setRemovedCards([]);
    setResults(null);
    setCalcError(null);
    setIsCalculating(false);
    setSplitHands(null);
    setActiveHand(0);
  }, []);

  const enterSplit = useCallback(() => {
    const pc = stateRef.current.playerCards;
    if (!isPair(pc)) return; // SAFETY: only splittable from a pair
    setSplitHands([[pc[0]], [pc[1]]]);
    setActiveHand(0);
  }, []);

  const pv = playerCards.length > 0 ? handValue(playerCards) : null;
  const soft = playerCards.length > 0 ? isSoft(playerCards) : false;
  const tc = results && isFinite(results.trueCount) ? results.trueCount : 0;

  // Live Hi-Lo count from every visible card — independent of whether a full hand has
  // been entered, so the meter is always populated. Same basis as getShoe(), so it
  // agrees with the true count shown in the results banner.
  const liveShoe = buildShoeFromSeen(rules, [...playerCards, ...dealerCards, ...removedCards]);
  const liveCounts = computeCounts(liveShoe, rules.numDecks);
  const cardsSeen = rules.numDecks * 52 - shoeTotal(liveShoe);

  const actionOrder = ['stand','hit','double','split','surrender','insurance'];
  const evEntries = results
    ? actionOrder.filter(a => results[a] !== undefined && isFinite(results[a])).map(a => [a, results[a]])
    : [];

  const panelStyle = {
    background: 'rgba(10,25,10,0.8)', border: '1px solid #1e3e1e',
    borderRadius: '12px', padding: '20px', marginBottom: '16px',
    boxShadow: '0 4px 24px rgba(0,0,0,0.4)'
  };
  const labelStyle10 = { fontSize: '10px', letterSpacing: '3px', color: '#4a7a4a', textTransform: 'uppercase', fontFamily: "'Courier Prime',monospace", marginBottom: '16px' };
  const monoSm = { fontFamily: "'Courier Prime',monospace" };

  return (
    <div style={{ minHeight: '100vh', background: '#070f07', fontFamily: "'Georgia', serif", color: '#c8e6c8', position: 'relative', overflow: 'hidden' }}>
      <div style={{ position: 'fixed', inset: 0, pointerEvents: 'none', zIndex: 0, background: `radial-gradient(ellipse 80% 60% at 50% 0%, #0d250d 0%, transparent 60%), radial-gradient(ellipse 60% 40% at 80% 100%, #0a1a0a 0%, transparent 50%), repeating-linear-gradient(45deg, transparent, transparent 2px, rgba(255,255,255,0.008) 2px, rgba(255,255,255,0.008) 4px)` }} />

      <div style={{ position: 'relative', zIndex: 1, maxWidth: '900px', margin: '0 auto', padding: '32px 20px' }}>

        {/* Header */}
        <div style={{ textAlign: 'center', marginBottom: '40px' }}>
          <div style={{ fontSize: '11px', letterSpacing: '6px', textTransform: 'uppercase', color: '#4a7a4a', ...monoSm, marginBottom: '8px' }}>♠ Advantage Play System ♥</div>
          <h1 style={{ fontSize: 'clamp(28px,5vw,48px)', fontWeight: '400', color: '#e8f5e8', letterSpacing: '2px', margin: '0 0 6px', textShadow: '0 0 40px rgba(100,200,100,0.15)', fontStyle: 'italic' }}>
            Expected Value Engine
          </h1>
          <p style={{ fontSize: '13px', color: '#4a7a4a', letterSpacing: '1px', ...monoSm, margin: 0 }}>
            Statistical Blackjack Optimizer · Hi-Lo Card Counting · Exact Probability Trees
          </p>
        </div>

        {/* Tabs */}
        <div style={{ display: 'flex', gap: '2px', marginBottom: '28px', borderBottom: '1px solid #1a3a1a' }}>
          {[['simulator','◉  Simulator'],['strategy','▦  Strategy Matrix'],['about','∿  Methodology']].map(([id, label]) => (
            <button key={id} onClick={() => setActiveTab(id)} style={{
              padding: '10px 20px', fontSize: '11px', letterSpacing: '2px', textTransform: 'uppercase',
              ...monoSm, background: 'none', border: 'none',
              color: activeTab === id ? '#f0c040' : '#4a7a4a',
              borderBottom: activeTab === id ? '2px solid #f0c040' : '2px solid transparent',
              cursor: 'pointer', transition: 'all 0.2s', marginBottom: '-1px'
            }}>{label}</button>
          ))}
        </div>

        {/* Live true-count meter — always visible across every tab */}
        <TrueCountMeter
          running={liveCounts.running}
          trueCount={liveCounts.trueCount}
          decksRemaining={liveCounts.decksRemaining}
          cardsSeen={cardsSeen}
        />

        {activeTab === 'simulator' && (
          <div style={{ display: 'grid', gridTemplateColumns: '1fr 1fr', gap: '20px' }}>

            {/* LEFT — Inputs */}
            <div>
              {/* Casino Rules */}
              <div style={panelStyle}>
                <div style={labelStyle10}>Casino Rules</div>

                <label style={{ display: 'flex', justifyContent: 'space-between', alignItems: 'center', marginBottom: '12px', fontSize: '13px', color: '#8ab88a' }}>
                  Decks
                  <select value={rules.numDecks} onChange={e => setRules(r => ({ ...r, numDecks: +e.target.value }))}
                    style={{ background: '#0d1a0d', border: '1px solid #2a4a2a', color: '#c8e6c8', padding: '4px 8px', borderRadius: '4px', fontSize: '13px', ...monoSm }}>
                    {[1,2,4,6,8].map(n => <option key={n} value={n}>{n} {n===1?'Deck':'Decks'}</option>)}
                  </select>
                </label>

                <label style={{ display: 'flex', justifyContent: 'space-between', alignItems: 'center', marginBottom: '12px', fontSize: '13px', color: '#8ab88a' }}>
                  Blackjack Pays
                  <select value={rules.bjPays} onChange={e => setRules(r => ({ ...r, bjPays: +e.target.value }))}
                    style={{ background: '#0d1a0d', border: '1px solid #2a4a2a', color: '#c8e6c8', padding: '4px 8px', borderRadius: '4px', fontSize: '13px', ...monoSm }}>
                    <option value={1.5}>3:2 (1.5×)</option>
                    <option value={1.2}>6:5 (1.2×)</option>
                    <option value={1.0}>1:1 (even)</option>
                  </select>
                </label>

                {[['hitSoft17','Dealer Hits Soft 17'],['doubleAfterSplit','Double After Split'],['surrenderAllowed','Late Surrender']].map(([key, label]) => (
                  <label key={key} style={{ display: 'flex', justifyContent: 'space-between', alignItems: 'center', marginBottom: '10px', fontSize: '13px', color: '#8ab88a', cursor: 'pointer' }}>
                    {label}
                    <div onClick={() => setRules(r => ({ ...r, [key]: !r[key] }))} style={{
                      width: '36px', height: '18px', borderRadius: '9px',
                      background: rules[key] ? '#2d6a2d' : '#1a2a1a',
                      border: `1px solid ${rules[key] ? '#4a9a4a' : '#2a3a2a'}`,
                      position: 'relative', cursor: 'pointer', transition: 'all 0.2s',
                      boxShadow: rules[key] ? '0 0 8px rgba(74,154,74,0.3)' : 'none'
                    }}>
                      <div style={{ position: 'absolute', top: '2px', left: rules[key] ? '18px' : '2px', width: '12px', height: '12px', borderRadius: '50%', background: rules[key] ? '#7aba7a' : '#4a5a4a', transition: 'left 0.2s' }} />
                    </div>
                  </label>
                ))}

                <button onClick={resetAll} style={{ marginTop: '8px', width: '100%', background: 'none', border: '1px solid #2a3a2a', color: '#4a6a4a', borderRadius: '6px', padding: '6px', fontSize: '10px', letterSpacing: '2px', textTransform: 'uppercase', ...monoSm, cursor: 'pointer' }}>
                  Reset All Cards
                </button>
              </div>

              {/* Card Entry */}
              <div style={{ ...panelStyle, marginBottom: 0 }}>
                <div style={{ fontSize: '10px', letterSpacing: '3px', color: '#4a7a4a', textTransform: 'uppercase', ...monoSm, marginBottom: '4px' }}>Deal Cards</div>
                <div style={{ fontSize: '10px', color: '#3a5a3a', ...monoSm, marginBottom: '12px' }}>
                  {playerCards.length < 2 ? 'Click to add player cards'
                    : !dealerUpcard ? 'Now add dealer upcard'
                    : optimalIsStand ? 'Stand — click to add dealer cards'
                    : 'Click to add more player cards'}
                </div>

                <div style={{ display: 'grid', gridTemplateColumns: 'repeat(7,1fr)', gap: '4px', marginBottom: '14px' }}>
                  {RANKS.map(rank => (
                    <button key={rank}
                      style={{ padding: '6px 2px', fontSize: '12px', ...monoSm, fontWeight: '700', background: '#0d1a0d', border: '1px solid #2a4a2a', color: '#b8e0b8', borderRadius: '5px', cursor: 'pointer', transition: 'all 0.15s' }}
                      onMouseOver={e => e.currentTarget.style.background = '#1a3a1a'}
                      onMouseOut={e => e.currentTarget.style.background = '#0d1a0d'}
                      onClick={() => {
                        if (playerCards.length < 2) addCard('player', rank);
                        else if (!dealerUpcard) addCard('dealer', rank);
                        else if (optimalIsStand) addCard('dealer', rank);
                        else addCard('player', rank);
                      }}>
                      {rank}
                    </button>
                  ))}
                </div>

                {/* Player hand */}
                <div style={{ marginBottom: '10px' }}>
                  <div style={{ fontSize: '10px', letterSpacing: '2px', color: '#4a7a4a', ...monoSm, marginBottom: '6px', display: 'flex', justifyContent: 'space-between', alignItems: 'center' }}>
                    <span>YOUR HAND {pv !== null ? `· ${soft ? 'Soft ' : ''}${pv}` : ''}</span>
                    {playerCards.length > 0 && <button onClick={clearPlayer} style={{ background: 'none', border: 'none', color: '#4a7a4a', cursor: 'pointer', fontSize: '10px', ...monoSm }}>CLEAR</button>}
                  </div>
                  <div style={{ display: 'flex', gap: '6px', flexWrap: 'wrap', minHeight: '36px', background: '#0a180a', borderRadius: '6px', padding: '6px', border: '1px solid #162616', alignItems: 'center' }}>
                    {playerCards.map((c, i) => <CardChip key={i} rank={c} onRemove={() => removePlayerCard(i)} />)}
                    {playerCards.length === 0 && <span style={{ fontSize: '11px', color: '#2a4a2a', ...monoSm }}>Click ranks above to add cards</span>}
                  </div>
                  {playerCards.length > 0 && isBust(playerCards) && (
                    <div style={{ fontSize: '10px', color: '#f87171', ...monoSm, marginTop: '4px' }}>Player busts!</div>
                  )}
                </div>

                {/* Dealer hand */}
                <div style={{ marginBottom: '10px' }}>
                  <div style={{ fontSize: '10px', letterSpacing: '2px', color: '#4a7a4a', ...monoSm, marginBottom: '6px', display: 'flex', justifyContent: 'space-between', alignItems: 'center' }}>
                    <span>DEALER HAND {dealerCards.length > 0 ? `· ${isSoft(dealerCards) ? 'Soft ' : ''}${handValue(dealerCards)}` : ''}</span>
                    {dealerCards.length > 0 && <button onClick={() => setDealerCards([])} style={{ background: 'none', border: 'none', color: '#4a7a4a', cursor: 'pointer', fontSize: '10px', ...monoSm }}>CLEAR</button>}
                  </div>
                  <div style={{ display: 'flex', gap: '6px', flexWrap: 'wrap', minHeight: '36px', background: '#0a180a', borderRadius: '6px', padding: '6px', border: '1px solid #162616', alignItems: 'center' }}>
                    {dealerCards.map((c, i) => <CardChip key={i} rank={c} onRemove={() => setDealerCards(p => p.filter((_, j) => j !== i))} />)}
                    {dealerCards.length === 0 && <span style={{ fontSize: '11px', color: '#2a4a2a', ...monoSm }}>{playerCards.length >= 2 ? 'Add dealer upcard' : 'Add player cards first'}</span>}
                  </div>
                  {dealerCards.length > 0 && isBust(dealerCards) && (
                    <div style={{ fontSize: '10px', color: '#4ade80', ...monoSm, marginTop: '4px' }}>Dealer busts!</div>
                  )}
                </div>

                {/* Seen cards */}
                <div>
                  <div style={{ fontSize: '10px', letterSpacing: '2px', color: '#4a7a4a', ...monoSm, marginBottom: '6px', display: 'flex', justifyContent: 'space-between', alignItems: 'center' }}>
                    <span>SEEN CARDS (adjusts shoe)</span>
                    {removedCards.length > 0 && <button onClick={() => setRemovedCards([])} style={{ background: 'none', border: 'none', color: '#4a7a4a', cursor: 'pointer', fontSize: '10px', ...monoSm }}>CLEAR</button>}
                  </div>
                  {(playerCards.length > 0 || dealerCards.length > 0) && (
                    <div style={{ display: 'flex', gap: '4px', flexWrap: 'wrap', marginBottom: '6px', alignItems: 'center' }}>
                      <span style={{ fontSize: '9px', color: '#3a5a3a', ...monoSm }}>QUICK ADD →</span>
                      {[...playerCards, ...dealerCards].filter(isValidRank).map((c, i) => (
                        <button key={i} onClick={() => addCard('removed', c)}
                          style={{ background: '#0d1a0d', border: '1px solid #2a4a2a', color: '#7aaa7a', borderRadius: '4px', padding: '2px 7px', fontSize: '10px', ...monoSm, cursor: 'pointer', fontWeight: '700' }}
                          title={`Mark ${c} as seen`}>{c}</button>
                      ))}
                    </div>
                  )}
                  <div style={{ display: 'flex', gap: '4px', flexWrap: 'wrap', minHeight: '30px', background: '#0a180a', borderRadius: '6px', padding: '5px', border: '1px solid #162616', alignItems: 'center' }}>
                    {removedCards.map((c, i) => <CardChip key={i} rank={c} small onRemove={() => setRemovedCards(p => p.filter((_, j) => j !== i))} />)}
                    <select defaultValue="" onChange={e => { if (e.target.value) { addCard('removed', e.target.value); e.target.value = ''; } }}
                      style={{ background: 'none', border: '1px dashed #2a4a2a', color: '#4a7a4a', borderRadius: '4px', padding: '2px 6px', fontSize: '10px', ...monoSm, cursor: 'pointer' }}>
                      <option value="" disabled>+ Any rank</option>
                      {RANKS.map(r => <option key={r} value={r}>{r}</option>)}
                    </select>
                  </div>
                </div>
              </div>
            </div>

            {/* RIGHT — Results */}
            <div>
              {splitHands && (
                <SplitPlay
                  splitHands={splitHands}
                  setSplitHands={setSplitHands}
                  activeHand={activeHand}
                  setActiveHand={setActiveHand}
                  dealerCards={dealerCards}
                  removedCards={removedCards}
                  rules={rules}
                  onExit={() => { setSplitHands(null); setActiveHand(0); }}
                />
              )}

              {!splitHands && isCalculating && (
                <div style={{ ...panelStyle, textAlign: 'center', color: '#4a7a4a', fontSize: '12px', ...monoSm }}>
                  Computing probability tree...
                </div>
              )}

              {!splitHands && calcError && !isCalculating && (
                <div style={{ ...panelStyle, color: '#f87171', fontSize: '12px', ...monoSm }}>
                  <div style={{ marginBottom: '6px', fontSize: '10px', letterSpacing: '2px', textTransform: 'uppercase' }}>Calculation Error</div>
                  {calcError}
                </div>
              )}

              {!splitHands && results && !isCalculating && !calcError && (
                <div>
                  {/* Optimal action banner */}
                  <div style={{ background: 'linear-gradient(135deg, #0d2a0d, #1a3a1a)', border: '1px solid #f0c04033', borderRadius: '12px', padding: '20px', marginBottom: '16px', boxShadow: '0 0 30px rgba(240,192,64,0.08)', position: 'relative', overflow: 'hidden' }}>
                    <div style={{ position: 'absolute', top: 0, right: 0, width: '120px', height: '120px', background: 'radial-gradient(circle, rgba(240,192,64,0.06), transparent 70%)' }} />
                    <div style={{ fontSize: '10px', letterSpacing: '3px', color: '#8a8a4a', textTransform: 'uppercase', ...monoSm, marginBottom: '8px' }}>Optimal Play</div>
                    <div style={{ fontSize: '32px', fontWeight: '400', letterSpacing: '2px', color: '#f0c040', fontStyle: 'italic', marginBottom: '6px' }}>
                      {results.optimal.charAt(0).toUpperCase() + results.optimal.slice(1)}
                    </div>
                    <div style={{ display: 'flex', gap: '16px', flexWrap: 'wrap' }}>
                      <span style={{ fontSize: '11px', ...monoSm, color: '#8ab88a' }}>
                        EV: <strong style={{ color: results.optimalEV > 0 ? '#4ade80' : '#f87171' }}>
                          {results.optimalEV > 0 ? '+' : ''}{(results.optimalEV * 100).toFixed(2)}%
                        </strong>
                      </span>
                      <span style={{ fontSize: '11px', ...monoSm, color: '#8ab88a' }}>
                        True Count: <strong style={{ color: tc > 1 ? '#4ade80' : tc < -1 ? '#f87171' : '#fbbf24' }}>
                          {tc > 0 ? '+' : ''}{tc.toFixed(1)}
                        </strong>
                      </span>
                      <span style={{ fontSize: '11px', ...monoSm, color: '#8ab88a' }}>
                        Shoe Used: <strong style={{ color: '#c8e6c8' }}>{(results.deckPenetration || 0).toFixed(0)}%</strong>
                      </span>
                    </div>
                    {results.optimal === 'split' && (
                      <button onClick={enterSplit} style={{
                        marginTop: '16px', width: '100%', background: '#c084fc1a',
                        border: '1px solid #c084fc', color: '#d8b4fe', borderRadius: '8px',
                        padding: '9px', fontSize: '11px', letterSpacing: '2px', textTransform: 'uppercase',
                        ...monoSm, cursor: 'pointer', fontWeight: '700'
                      }}>
                        ▶ Play out split hands
                      </button>
                    )}
                  </div>

                  {/* EV bars */}
                  <div style={panelStyle}>
                    <div style={{ ...labelStyle10, marginBottom: '16px' }}>Action EVs (per unit bet)</div>
                    {evEntries.map(([action, ev]) => (
                      <EVBar key={action}
                        label={action === 'insurance' ? 'Insurance (side bet EV)' : action}
                        value={ev}
                        optimal={action === results.optimal}
                        color={ACTION_COLORS[action] || '#6a9a6a'}
                      />
                    ))}
                  </div>

                  {/* Dealer distribution */}
                  {dealerUpcard && results.dealerDist && (
                    <div style={panelStyle}>
                      <div style={{ ...labelStyle10, marginBottom: '14px' }}>Dealer Final Distribution</div>
                      {Object.entries(results.dealerDist).map(([k, v]) =>
                        v > 0.001 ? (
                          <div key={k} style={{ display: 'flex', justifyContent: 'space-between', marginBottom: '5px', fontSize: '12px', ...monoSm }}>
                            <span style={{ color: '#8ab88a' }}>{k === 'bj' ? 'Blackjack' : k === 'bust' ? 'Bust (>21)' : `Total ${k}`}</span>
                            <span style={{ color: k === 'bust' ? '#4ade80' : '#c8e6c8' }}>{(v * 100).toFixed(1)}%</span>
                          </div>
                        ) : null
                      )}
                    </div>
                  )}

                  {/* Basic strategy reference */}
                  {dealerUpcard && playerCards.length >= 2 && (
                    <div style={{ background: 'rgba(10,15,10,0.6)', border: '1px solid #162616', borderRadius: '8px', padding: '12px' }}>
                      <div style={{ fontSize: '10px', letterSpacing: '2px', color: '#4a7a4a', ...monoSm, marginBottom: '6px' }}>BASIC STRATEGY REFERENCE</div>
                      <div style={{ fontSize: '13px', ...monoSm, color: '#8ab88a' }}>
                        vs {dealerUpcard}: <strong style={{ color: '#c8e6c8' }}>
                          {basicStrategyAction(playerCards, dealerUpcard, rules.surrenderAllowed)}
                        </strong>
                      </div>
                    </div>
                  )}
                </div>
              )}

              {!splitHands && !results && !isCalculating && !calcError && (
                <div style={{ background: 'rgba(10,25,10,0.6)', border: '1px dashed #1e3e1e', borderRadius: '12px', padding: '40px 20px', textAlign: 'center', color: '#2a4a2a', ...monoSm, fontSize: '13px' }}>
                  <div style={{ fontSize: '32px', marginBottom: '12px', opacity: 0.3 }}>♠ ♥ ♦ ♣</div>
                  Add your two cards and the dealer upcard<br />to compute optimal strategy &amp; EV
                </div>
              )}
            </div>
          </div>
        )}

        {activeTab === 'strategy' && <StrategyMatrix surrenderAllowed={rules.surrenderAllowed} />}
        {activeTab === 'about' && <Methodology />}

      </div>
    </div>
  );
}

export default function App() {
  return (
    <ErrorBoundary>
      <SimulatorApp />
    </ErrorBoundary>
  );
}

// Always-on Hi-Lo count readout. Shows the true count prominently, with the running
// count, decks remaining, and cards seen as supporting context.
function TrueCountMeter({ running, trueCount, decksRemaining, cardsSeen }) {
  const mono = { fontFamily: "'Courier Prime',monospace" };
  const tc = isFinite(trueCount) ? trueCount : 0;
  const rc = isFinite(running) ? running : 0;
  // Color by player advantage: higher counts favor the player.
  const color = tc >= 2 ? '#4ade80' : tc >= 1 ? '#a3e635' : tc <= -2 ? '#f87171' : tc < 0 ? '#fb923c' : '#fbbf24';
  const verdict = tc >= 1 ? 'Player edge' : tc <= -1 ? 'House edge' : 'Neutral';

  const stat = (label, value) => (
    <div key={label} style={{ textAlign: 'right' }}>
      <div style={{ fontSize: '9px', letterSpacing: '2px', textTransform: 'uppercase', color: '#3a5a3a', ...mono }}>{label}</div>
      <div style={{ fontSize: '15px', color: '#c8e6c8', fontWeight: '700', ...mono }}>{value}</div>
    </div>
  );

  return (
    <div style={{
      display: 'flex', alignItems: 'center', justifyContent: 'space-between', gap: '16px', flexWrap: 'wrap',
      background: 'linear-gradient(135deg, #0a1a0a, #0d250d)', border: `1px solid ${color}33`,
      borderRadius: '12px', padding: '14px 20px', marginBottom: '24px', boxShadow: `0 0 24px ${color}11`
    }}>
      <div style={{ display: 'flex', alignItems: 'baseline', gap: '12px' }}>
        <span style={{ fontSize: '10px', letterSpacing: '3px', textTransform: 'uppercase', color: '#4a7a4a', ...mono }}>True Count</span>
        <span style={{ fontSize: '34px', fontWeight: '700', lineHeight: 1, color, textShadow: `0 0 16px ${color}55`, ...mono }}>
          {tc > 0 ? '+' : ''}{tc.toFixed(1)}
        </span>
        <span style={{ fontSize: '11px', color, ...mono }}>{verdict}</span>
      </div>
      <div style={{ display: 'flex', gap: '18px', flexWrap: 'wrap' }}>
        {stat('Running', `${rc > 0 ? '+' : ''}${rc}`)}
        {stat('Decks Left', (isFinite(decksRemaining) ? decksRemaining : 0).toFixed(1))}
        {stat('Cards Seen', String(Math.max(0, Math.round(cardsSeen || 0))))}
      </div>
    </div>
  );
}

// Interactive play-out of a split. Each of the two hands is dealt and scored
// independently via computeSplitHandEVs against the live shoe.
function SplitPlay({ splitHands, setSplitHands, activeHand, setActiveHand, dealerCards, removedCards, rules, onExit }) {
  const monoSm = { fontFamily: "'Courier Prime',monospace" };
  const panelStyle = {
    background: 'rgba(10,25,10,0.8)', border: '1px solid #1e3e1e',
    borderRadius: '12px', padding: '20px', marginBottom: '16px',
    boxShadow: '0 4px 24px rgba(0,0,0,0.4)'
  };
  const labelStyle10 = { fontSize: '10px', letterSpacing: '3px', color: '#4a7a4a', textTransform: 'uppercase', ...monoSm, marginBottom: '16px' };

  const upcard = dealerCards[0] || null;
  const isAceSplit = splitHands[0] && splitHands[0][0] === 'A';
  const maxPerHand = isAceSplit ? 2 : 8;

  // The shoe excludes the dealer cards, any seen cards, and every card dealt to either
  // split hand (the pair's base cards live inside splitHands, not in playerCards).
  const shoe = buildShoeFromSeen(rules, [...dealerCards, ...removedCards, ...splitHands.flat()]);

  const dealToActive = (rank) => {
    if (!isValidRank(rank)) return;
    setSplitHands(hands => hands.map((h, i) => {
      if (i !== activeHand) return h;
      if (h.length >= maxPerHand) return h; // SAFETY: cap (aces get one card only)
      return [...h, rank];
    }));
  };

  const removeFromHand = (handIdx, cardIdx) => {
    setSplitHands(hands => hands.map((h, i) =>
      i === handIdx ? h.filter((_, j) => j !== cardIdx) : h
    ));
  };

  // Per-hand EVs — only once a hand has its second card. Wrapped like the main effect.
  const handResults = splitHands.map(h => {
    if (!upcard || h.length < 2) return null;
    try { return computeSplitHandEVs(h, upcard, shoe, rules, { isAceSplit }); }
    catch (e) { return { error: e.message || 'Calculation failed.' }; }
  });

  const actionOrder = ['stand', 'hit', 'double', 'split'];
  const cap = s => s.charAt(0).toUpperCase() + s.slice(1);

  return (
    <div>
      {/* Header */}
      <div style={{ ...panelStyle, marginBottom: '16px', display: 'flex', justifyContent: 'space-between', alignItems: 'center' }}>
        <div>
          <div style={{ fontSize: '10px', letterSpacing: '3px', color: '#c084fc', textTransform: 'uppercase', ...monoSm }}>Split Play-Out</div>
          <div style={{ fontSize: '11px', color: '#7aaa7a', ...monoSm, marginTop: '4px' }}>
            Dealer shows <strong style={{ color: '#c8e6c8' }}>{upcard || '—'}</strong>
            {isAceSplit && ' · split aces take one card each'}
          </div>
        </div>
        <button onClick={onExit} style={{
          background: 'none', border: '1px solid #2a3a2a', color: '#7aaa7a', borderRadius: '6px',
          padding: '6px 12px', fontSize: '10px', letterSpacing: '2px', textTransform: 'uppercase', ...monoSm, cursor: 'pointer'
        }}>← Back</button>
      </div>

      {/* Rank pad — deals to the active hand */}
      <div style={{ ...panelStyle }}>
        <div style={{ fontSize: '10px', letterSpacing: '2px', color: '#4a7a4a', ...monoSm, marginBottom: '10px' }}>
          DEALING TO <span style={{ color: '#c084fc', fontWeight: '700' }}>HAND {activeHand + 1}</span> — click a rank
        </div>
        <div style={{ display: 'grid', gridTemplateColumns: 'repeat(7,1fr)', gap: '4px' }}>
          {RANKS.map(rank => (
            <button key={rank}
              style={{ padding: '6px 2px', fontSize: '12px', ...monoSm, fontWeight: '700', background: '#0d1a0d', border: '1px solid #2a4a2a', color: '#b8e0b8', borderRadius: '5px', cursor: 'pointer', transition: 'all 0.15s' }}
              onMouseOver={e => e.currentTarget.style.background = '#1a3a1a'}
              onMouseOut={e => e.currentTarget.style.background = '#0d1a0d'}
              onClick={() => dealToActive(rank)}>
              {rank}
            </button>
          ))}
        </div>
      </div>

      {/* The two hands */}
      {splitHands.map((hand, idx) => {
        const isActive = idx === activeHand;
        const res = handResults[idx];
        const hv = handValue(hand);
        const soft = isSoft(hand);
        const full = hand.length >= maxPerHand;
        return (
          <div key={idx} onClick={() => setActiveHand(idx)} style={{
            ...panelStyle, cursor: 'pointer',
            border: `1px solid ${isActive ? '#c084fc' : '#1e3e1e'}`,
            boxShadow: isActive ? '0 0 20px rgba(192,132,252,0.12)' : panelStyle.boxShadow
          }}>
            <div style={{ display: 'flex', justifyContent: 'space-between', alignItems: 'center', marginBottom: '10px' }}>
              <span style={{ fontSize: '11px', letterSpacing: '2px', ...monoSm, fontWeight: '700', color: isActive ? '#c084fc' : '#7aaa7a' }}>
                HAND {idx + 1} {hand.length > 0 ? `· ${soft ? 'Soft ' : ''}${hv}` : ''}
                {isActive && <span style={{ marginLeft: '8px', fontSize: '9px', color: '#c084fc' }}>● ACTIVE</span>}
              </span>
              {full && <span style={{ fontSize: '9px', color: '#4a7a4a', ...monoSm }}>{isAceSplit ? 'ONE CARD' : 'MAX'}</span>}
            </div>

            <div style={{ display: 'flex', gap: '6px', flexWrap: 'wrap', minHeight: '36px', background: '#0a180a', borderRadius: '6px', padding: '6px', border: '1px solid #162616', alignItems: 'center', marginBottom: '12px' }}>
              {hand.map((c, j) => (
                <CardChip key={j} rank={c} onRemove={(e) => { if (e) e.stopPropagation(); removeFromHand(idx, j); }} />
              ))}
            </div>

            {hand.length < 2 && (
              <div style={{ fontSize: '11px', color: '#fbbf24', ...monoSm }}>
                {isActive ? 'Deal the second card to this hand →' : 'Select this hand, then deal its second card'}
              </div>
            )}

            {res && res.error && (
              <div style={{ fontSize: '11px', color: '#f87171', ...monoSm }}>{res.error}</div>
            )}

            {res && !res.error && (
              <div>
                <div style={{ fontSize: '11px', ...monoSm, color: '#8ab88a', marginBottom: '12px' }}>
                  Optimal: <strong style={{ color: '#c084fc' }}>{cap(res.optimal)}</strong>
                  <span style={{ color: res.optimalEV > 0 ? '#4ade80' : '#f87171', marginLeft: '8px', fontWeight: '700' }}>
                    {res.optimalEV > 0 ? '+' : ''}{(res.optimalEV * 100).toFixed(2)}%
                  </span>
                </div>
                {actionOrder.filter(a => res[a] !== undefined && isFinite(res[a])).map(a => (
                  <EVBar key={a} label={a} value={res[a]} optimal={a === res.optimal} color={ACTION_COLORS[a] || '#6a9a6a'} />
                ))}
                {isAceSplit && <div style={{ fontSize: '10px', color: '#4a7a4a', ...monoSm, marginTop: '4px' }}>Split aces are frozen after one card.</div>}
              </div>
            )}
          </div>
        );
      })}

      <div style={{ ...labelStyle10, marginBottom: 0, textAlign: 'center', color: '#3a5a3a' }}>
        EVs are per unit bet on each hand
      </div>
    </div>
  );
}

function StrategyMatrix({ surrenderAllowed = true }) {
  const upcards = ['2','3','4','5','6','7','8','9','10','A'];
  const ACTION_SHORT = { 'Stand':'S','Hit':'H','Double':'D','Split':'SP','Surrender':'R' };
  const ACTION_COLOR = { 'Stand':'#60a5fa','Hit':'#4ade80','Double':'#f0c040','Split':'#c084fc','Surrender':'#f87171' };
  const monoSm = { fontFamily: "'Courier Prime',monospace" };

  const Cell = ({ cards, upcard }) => {
    try {
      const action = basicStrategyAction(cards, upcard, surrenderAllowed);
      const short = ACTION_SHORT[action] || action[0];
      return <td style={{ textAlign:'center', padding:'5px 3px', fontSize:'10px', ...monoSm, fontWeight:'700', color: ACTION_COLOR[action]||'#c8e6c8', background:'rgba(10,20,10,0.5)', border:'1px solid #1a2a1a' }}>{short}</td>;
    } catch { return <td style={{ textAlign:'center', color:'#4a4a4a' }}>?</td>; }
  };

  const hardHand = t => {
    const a = Math.min(t - 2, 10);
    const b = t - a;
    return [String(a), b === 11 ? 'A' : String(b)];
  };

  const hardTotals = [8,9,10,11,12,13,14,15,16,17];
  const softTotals = [13,14,15,16,17,18,19];
  const pairs = ['A','2','3','4','5','6','7','8','9','10'];
  const thStyle = { fontSize:'10px', color:'#8ab88a', ...monoSm, padding:'4px', textAlign:'center', borderBottom:'1px solid #1a3a1a' };
  const rowLabel = (extra={}) => ({ fontSize:'11px', color:'#8ab88a', padding:'4px 8px', ...monoSm, fontWeight:'700', borderBottom:'1px solid #0d1a0d', whiteSpace:'nowrap', ...extra });
  const sectionTitle = t => <div style={{ fontSize:'10px', letterSpacing:'3px', color:'#4a7a4a', textTransform:'uppercase', ...monoSm, margin:'24px 0 10px' }}>{t}</div>;

  return (
    <div style={{ fontSize:'12px' }}>
      <div style={{ marginBottom:'20px', fontSize:'11px', ...monoSm, color:'#6a9a6a', letterSpacing:'1px' }}>
        LEGEND: &nbsp;{Object.entries(ACTION_COLOR).map(([a,c]) => <span key={a} style={{ color:c, marginRight:'12px' }}>{ACTION_SHORT[a]} = {a}</span>)}
      </div>
      {sectionTitle('Hard Totals')}
      <div style={{ overflowX:'auto', marginBottom:'8px' }}>
        <table style={{ borderCollapse:'collapse', width:'100%' }}>
          <thead><tr><th style={{ ...thStyle, textAlign:'left' }}>Total</th>{upcards.map(u=><th key={u} style={thStyle}>{u}</th>)}</tr></thead>
          <tbody>{hardTotals.map(t=><tr key={t}><td style={rowLabel()}>{t}</td>{upcards.map(u=><Cell key={u} cards={hardHand(t)} upcard={u}/>)}</tr>)}</tbody>
        </table>
      </div>
      {sectionTitle('Soft Totals (Ace + X)')}
      <div style={{ overflowX:'auto', marginBottom:'8px' }}>
        <table style={{ borderCollapse:'collapse', width:'100%' }}>
          <thead><tr><th style={{ ...thStyle, textAlign:'left' }}>A +</th>{upcards.map(u=><th key={u} style={thStyle}>{u}</th>)}</tr></thead>
          <tbody>{softTotals.map(t=><tr key={t}><td style={rowLabel()}>{t-11}</td>{upcards.map(u=><Cell key={u} cards={['A',String(t-11)]} upcard={u}/>)}</tr>)}</tbody>
        </table>
      </div>
      {sectionTitle('Pairs')}
      <div style={{ overflowX:'auto' }}>
        <table style={{ borderCollapse:'collapse', width:'100%' }}>
          <thead><tr><th style={{ ...thStyle, textAlign:'left' }}>Pair</th>{upcards.map(u=><th key={u} style={thStyle}>{u}</th>)}</tr></thead>
          <tbody>{pairs.map(p=><tr key={p}><td style={rowLabel({ color:'#c084fc' })}>{p} + {p}</td>{upcards.map(u=><Cell key={u} cards={[p,p]} upcard={u}/>)}</tr>)}</tbody>
        </table>
      </div>
    </div>
  );
}

function Methodology() {
  const sections = [
    ['Core Algorithm',`The EV engine uses exact recursive probability trees over the live shoe state. For each player action, it computes the full probability-weighted outcome across every possible card draw sequence.

Stand EV: compares player total against the complete dealer final-total distribution (17–21, bust, blackjack), weighted by exact shoe-state probabilities.

Hit EV: depth-3 recursive lookahead — for each drawn card, computes optimal subsequent action and weights by draw probability.

Double EV: one forced draw, outcome scaled ×2. Split EV: each hand evaluated with full optimal play (Aces get one card only per standard rules).`],
    ['Dealer Distribution',`Dealer final totals are computed via exact recursive enumeration. Starting from the upcard, the function walks every possible draw sequence, accumulating probability mass at each terminal state.

Terminal conditions: stand on hard 17+; stand on soft 17 if H17 is off; bust >21; natural blackjack on initial 21. Exact probabilities, not Monte Carlo.`],
    ['Hi-Lo Card Counting',`True Count = Running Count ÷ Decks Remaining

Low cards (2–6): RC +1 · Neutral (7–9): 0 · High cards (10–A): −1

Shoe state updates in real-time. Use "Seen Cards" to record all observed cards for accurate composition throughout a shoe.`],
    ['Insurance EV',`Insurance is a side bet paying 2:1, costing half the original bet.

EV (as fraction of original bet) = P(ten) × 0.5 − P(not ten) × 0.5

Only profitable when P(ten in shoe) > 1/3, i.e. True Count ≥ +3 in Hi-Lo.`],
    ['House Edge Context',`Standard 6-deck H17 DAS rules: approximately −0.45% to −0.65% house edge with perfect basic strategy. Each +1 True Count unit adds roughly +0.5% player advantage.

This tool computes per-decision EVs, enabling optimal in-hand decisions at any game state.`],
  ];

  return (
    <div style={{ maxWidth:'600px' }}>
      {sections.map(([title, body]) => (
        <div key={title} style={{ marginBottom:'28px' }}>
          <div style={{ fontSize:'10px', letterSpacing:'3px', color:'#f0c040', textTransform:'uppercase', fontFamily:"'Courier Prime',monospace", marginBottom:'10px' }}>{title}</div>
          <div style={{ fontSize:'13px', lineHeight:'1.8', color:'#8ab88a', whiteSpace:'pre-line', fontFamily:"'Courier Prime',monospace" }}>{body}</div>
        </div>
      ))}
    </div>
  );
}
