export function exposureMarks(model, progress, photonScale, motionScale) {
  const elapsed = (model.p.exposureMs * progress) / 100;
  const travel = (model.motionPixels * progress) / 100;
  const photonWidth = (360 * model.photons) / photonScale;
  const motionEnd = 16 + model.motionPixels * motionScale;
  const pointX = 16 + travel * motionScale;
  return `<text x="16" y="17">均匀背景：累积光子</text>
    <rect x="16" y="30" width="${photonWidth}" height="22" fill="#448b98" opacity=".15"/>
    <rect x="16" y="30" width="${(photonWidth * progress) / 100}" height="22" fill="#448b98" opacity=".7"/>
    <text x="16" y="78">移动点：按时间积分的轨迹</text>
    <path d="M16 108H${motionEnd}" stroke="#b47b43" opacity=".2" stroke-width="13"/>
    <path d="M16 108H${pointX}" stroke="#b47b43" opacity=".7" stroke-width="13"/>
    <circle cx="${pointX}" cy="108" r="4" fill="#b47b43"/>
    <text x="16" y="146">${elapsed.toFixed(3)} ms / ${model.p.exposureMs.toFixed(3)} ms；轨迹 ${travel.toFixed(3)} px</text>`;
}
