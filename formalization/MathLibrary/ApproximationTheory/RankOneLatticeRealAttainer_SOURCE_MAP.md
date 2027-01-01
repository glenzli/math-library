# Approximation Theory — Ch79 Exercise 4 exact real cosine worst RMS attainer chosen before all shifts

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Exercise L92–96 / answer L4487–4497, anchors h-54e3f625f8508882 / h-704894b0a0323da8.

习题79.4完整配答：最小权重的真实非零对偶频率，固定选取原教材归一化余弦，实际 Fourier 双频、真实单位范数、真 Haar 积分零、任意实际平移规则输出原余弦，真实均方值为逆权重，并同时达到实值及全复值最坏均方根；先固定 f 再量化所有平移。 在已严格验收实际 RankOneLatticeRMS 定义与定理的基础上，构造固定连续函数 lRealAttainer(s,k) 为实际双频 Fourier series；精确证明 2/sqrt(2w)=sqrt(2/w)，原真实 Fourier 系数在 ±k 为1/sqrt(2w)，其他为零。实际 lMode 指数转为任意实代表的原教材余弦函数，实值、真加权 Hilbert 范数平方1、真 Haar 积分0；由于正反对偶频率全部通过实际 mask，逐个 θ 真实 lRule 等于 f(θ)，真实 Parseval 均方值为 w(k)^{-1}。已验收有限子水平集保证 k 最小权重达到；实际 L2 风险上界证明此同一显式 f 同时是实值与复值误差集合的最大元。最后存在固定 k,f 的量词在全 θ 之前，证明原配答关于输入不依赖平移的结论，而无须选择抽样后输入。
