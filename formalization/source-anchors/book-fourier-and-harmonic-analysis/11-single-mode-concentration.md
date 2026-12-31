# 单频卷积与圆周核的质量集中

习题 #h-af2814c26cdf9dd7。设 $K_n\in L^1(\mathbb T;\mathbb R)$ 几乎处处非负且按归一化 Haar 测度积分为一。证明对每个 $0<\delta<\pi$，远弧 $\{t: |t|_{\mathbb T}\ge\delta\}$ 的核质量趋于零，当且仅当 $\|e^{i\cdot}*K_n-e^{i\cdot}\|_2\to0$。

解答 #h-4cf4e06220235823（对应 @h-af2814c26cdf9dd7）。卷积逐点等于 $\widehat K_n(1)e^{ix}$，误差的 $L^2$ 范数为 $|\widehat K_n(1)-1|$。远弧质量乘 $1-\cos\delta$ 由 $1-\operatorname{Re}\widehat K_n(1)$ 控制。反向把积分分成近弧和远弧，利用 $|e^{-it}-1|\le |t|_{\mathbb T}$ 及 $|e^{-it}-1|\le2$ 给出误差上界。
