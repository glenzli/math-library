# 连续 Fourier 酉算子和二次相位 Gaussian 初始联合密度

命题 #h-18577488f0e62952（源式 11.3 及其完整上文）：设 $s,I_0>0$、$r=1/\ell^2\ge0$（$r=0$ 表示 $\ell=\infty$）、$\beta\in\mathbb R$。以实际概率测度 $N(0,r)$ 及实际联合平方可积复函数
$$
E(t,x)=\sqrt{I_0}\exp[-x^2/(4s^2)]\exp[i(tx+\beta x^2/2)]
$$
定义其二阶核 $W(x,y)=\mathbb E[E(t,x)\overline{E(t,y)}]$。强度不因二次相位改变，实际 Hilbert 协方差迹 $T=I_0\sqrt{2\pi}s$。令 $\alpha=1/(4s^2)+r>0$，则
$$
W(u+v/2,u-v/2)=I_0e^{-u^2/(2s^2)}e^{-\alpha v^2/2}e^{i\beta uv}.
$$
实际归一化 Fourier 积分 $(2\pi T)^{-1}\int e^{-ipv}W(u+v/2,u-v/2)\,dv$ 等于实概率密度 $g(u,p)=\mathrm{pdf}_{0,s^2}(u)\mathrm{pdf}_{\beta u,\alpha}(p)$。该密度逐点非负，二维积分为一；其概率测度恰为独立实 Gaussian $(U,Z)$（方差分别 $s^2,\alpha$）经 $(U,Z)\mapsto(U,\beta U+Z)$ 推前。实际一阶矩均为零，二阶矩给真实中心协方差
$$
\Sigma_0=\begin{pmatrix}s^2&\beta s^2\\\beta s^2&\beta^2s^2+\alpha\end{pmatrix},\qquad\det\Sigma_0=s^2\alpha=1/4+s^2r.
$$
仅此初始 Gaussian 模型具有该非负密度结论，不对一般核断言非负或传播剪切结论。

习题 #h-30287ed76513d2b5（源练习 11.4）：在复 $L^2(\mathbb R)$ 上，令 $U_\tau$ 由实际角频率 Fourier 乘子 $e^{-i\tau p^2/2}$ 定义，令 $K_\tau=U_\tau K_0U_\tau^*$。对任意有界复线性 $K_0$ 的特征值 $\lambda_j$ 与单位本征向量 $\psi_j$，证明 $U_\tau\psi_j$ 是 $K_\tau$ 同本征值的单位本征向量，并核对非零特征空间重数。

解答 #h-00e96ebe6df8711f（对应 @h-30287ed76513d2b5）：实际 Plancherel 等距同构 $\mathcal F$ 使用周频 $\xi=p/(2\pi)$，故 $U_\tau=\mathcal F^{-1}M_{\exp(-i\tau(2\pi\xi)^2/2)}\mathcal F$。中间模一乘子是满射线性等距，整体亦然，并严格满足 $U_\tau^*U_\tau=U_\tau U_\tau^*=1$。代入得 $K_\tau U_\tau\psi_j=\lambda_j U_\tau\psi_j$ 与单位范数；其逆 $U_\tau^*$ 将同特征值的本征向量送回原特征空间，给出复线性等价、有限维数（及非零谱重数）保持，不假设 Gaussian 核。对真实平方可积 Hilbert 随机场，此 $U_\tau$ 亦给协方差共轭及均方能量守恒。
