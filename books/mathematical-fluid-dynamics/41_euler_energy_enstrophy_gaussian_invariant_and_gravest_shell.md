# 第四十一章　有限 Euler 统计平衡为什么可以是 Gaussian，低谱壳何时吸收绝大部分能量

上一章证明了有限 Fourier Euler 截断同时保持两个二次积分以及相空间 Lebesgue 体积。现在选取一种概率权重，把总动能和涡量平方能放入指数密度。由于这两个量在 Fourier 坐标中是对角二次型，权重可精确归一化并分解为独立 Gaussian 模态。本章描述其归一化条件、各谱壳的期望和涨落，并证明接近一个有限维参数边界时发生的低壳主导现象。该概率律是不变测度而不自动是任何初态的终态，而且本章没有取无限多模态或无限流体区域的极限。

## 41.1　能量—涡量平方的 Gaussian 密度

沿用 (40.2) 的有限对称集合 $\mathcal K$、半集合 $\mathcal K_+$ 及坐标 $z_k=x_k+iy_k$。记 $\lambda_k=|k|^2>0$。上一章的守恒量可写为
$$
 E=\sum_{k\in\mathcal K_+}\frac{|z_k|^2}{\lambda_k},
 \qquad Z=\sum_{k\in\mathcal K_+}|z_k|^2 .
 \tag{41.1}
$$
这里不再乘 $1/2$，因为 (40.3) 中 $\pm k$ 成对出现在求和中，两个相同模平方项合并。

选择参数 $\alpha,\beta\in\mathbb R$，欲构造
$$
 d\mu_{\alpha,\beta}(z)=\frac1{\mathcal Z_{\alpha,\beta}}
                   e^{-\alpha E(z)-\beta Z(z)}
                   \prod_{k\in\mathcal K_+}dx_kdy_k.
 \tag{41.2}
$$
为免与涡量平方能 $Z$ 混淆，将归一化常数记为 $\mathcal Z_{\alpha,\beta}$。

**定理 41.1（Gaussian 不变概率律）。** 若且仅若
$$
 a_k=\beta+\alpha/\lambda_k>0,\qquad k\in\mathcal K_+,
 \tag{41.3}
$$
上式可归一化，且
$$
 \mathcal Z_{\alpha,\beta}
       =\prod_{k\in\mathcal K_+}\frac{\pi}{a_k}.
 \tag{41.4}
$$
在该概率律下，各复 $z_k$ 相互独立，实虚部各为方差 $1/(2a_k)$ 的中心实 Gaussian。此测度在有限 Euler 截断流下不变。

**证明。** 由 (41.1)，指数等于 $-\sum a_k|z_k|^2$，积分由非负 Fubini 分成各二维 Gaussian 积分。对 $a>0$，$\int_{\mathbb R^2}e^{-a(x^2+y^2)} dxdy=\pi/a$；若 $a\le0$ 则发散。所以全部 $a_k>0$ 恰为可归一的条件，并给 (41.4) 与独立 Gaussian 的密度。因为该概率权重仅是两个守恒量的函数，命题40.3 给不变性。证毕。

例如若固定 $\beta>0$，记 $\lambda_1=\min_{k\in\mathcal K_+}\lambda_k$，条件等价于 $\alpha>-\beta\lambda_1$：当 $\alpha\ge0$ 明显成立；当 $\alpha<0$，$a_k$ 随 $\lambda_k$ 增而增，最小值在 $\lambda_1$ 处。有限截断允许负的 $\alpha$ 在此范围内，这只是关于二次不变量指数权重的参数，并非普通流体在真实负温度热库中的推断。

## 41.2　模态能量的期望与涨落

对复 Gaussian 模态，$\pi^{-1}a_ke^{-a_k|z_k|^2}$ 在平面旋转下不变。用极坐标可知 $S_k=|z_k|^2$ 服从参数 $a_k$ 的指数分布（密度 $a_ke^{-a_k s}{\bf1}_{s\ge0}$）。故 $\mathbb E S_k=1/a_k$、$\operatorname{Var}(S_k)=1/a_k^2$，各 $S_k$ 相互独立。

**命题 41.2（守恒量在统计平衡中的均值及协方差）。** 对参数满足 (41.3) 的概率律，
$$
 \begin{aligned}
 \mathbb E E&=\sum_{k\in\mathcal K_+}\frac1{\alpha+\beta\lambda_k},&
 \mathbb E Z&=\sum_{k\in\mathcal K_+}\frac{\lambda_k}{\alpha+\beta\lambda_k},\\
 \operatorname{Var}(E)&=\sum_k\frac1{(\alpha+\beta\lambda_k)^2},&
 \operatorname{Var}(Z)&=\sum_k\frac{\lambda_k^2}{(\alpha+\beta\lambda_k)^2},\\
 \operatorname{Cov}(E,Z)&=\sum_k\frac{\lambda_k}{(\alpha+\beta\lambda_k)^2}.
 \end{aligned}
 \tag{41.5}
$$
后面各求和也均取半波数集合。

**证明。** 写 (41.1) 为 $E=\sum S_k/\lambda_k$、$Z=\sum S_k$。将独立指数变量的均值、方差代入，所有不同模式的交叉协方差均零。再用 $a_k=(\alpha+\beta\lambda_k)/\lambda_k$ 逐项化简即得。证毕。

若某个谱壳 $\Lambda$ 有 $m_\Lambda$ 个半波数，其能量 $E_\Lambda=\sum_{\lambda_k=\Lambda}S_k/\Lambda$ 是 $m_\Lambda$ 个独立、相同率 $\alpha+\beta\Lambda$ 的指数变量之和，因此是该整数形状参数的 Gamma 分布（可由卷积或 Laplace 变换得到）。其均值为 $m_\Lambda/(\alpha+\beta\Lambda)$、方差为 $m_\Lambda/(\alpha+\beta\Lambda)^2$。各谱壳的能量独立，其中单个样本的 $E,Z$ 仍随时间守恒：公式给概率分布中不同初值之间的变动，而不是同一条轨迹中 $E,Z$ 随时间改变。

## 41.3　参数趋近归一化边界，最低谱壳的统计主导

固定 $\beta>0$，假设 $\mathcal K$ 至少含两个不同的谱壳。记半集合中的最低谱壳数为 $m_1\ge1$，$\lambda_1=\min\lambda_k$，令
$$
 \alpha=-\beta\lambda_1+\delta,\qquad \delta>0.
$$
在最低壳中，每个模态的能量率 $\alpha+\beta\lambda_1=\delta$；在其他壳中为 $\beta(\lambda_k-\lambda_1)+\delta$。写 $E_1=\sum_{\lambda_k=\lambda_1}S_k/\lambda_1$ 和 $E_h=E-E_1$。

**定理 41.3（固定截断的低壳主导极限）。** 当 $\delta\downarrow0$，有
$$
 \delta E_1\ \sim\ \operatorname{Gamma}(m_1,1)\quad
 \text{严格同分布于每个 }\delta>0,\qquad
 E_h=O_{\mathbb P}(1),\qquad \frac{E_1}{E}\to1\ \text{依概率}.
 \tag{41.6}
$$
此外
$$
 \frac{\mathbb E E_1}{\mathbb E E}\to1,\quad
 \mathbb E(Z-\lambda_1 E)
   \longrightarrow\sum_{\lambda_k>\lambda_1}\frac1\beta
   =\frac{m-m_1}{\beta},
 \tag{41.7}
$$
其中 $m=|\mathcal K_+|$。

**证明。** 低壳各能量是独立率为 $\delta$ 的指数变量，乘 $\delta$ 后成为率一指数，求和恰为所述 Gamma。高壳各率均有固定正下界 $\beta(\lambda_k-\lambda_1)>0$，由于集合固定有限，高壳总能量期望一致有界，由 Markov 即得紧性。又 $\delta E_h\to0$ 依概率；而 $\delta E_1$ 的固定 Gamma 法在零点没有原子。对任意 $\epsilon>0$，先选 $a>0$ 使 $\mathbb P(\delta E_1<a)$ 足够小，再由 $\delta E_h\to0$ 使 $\mathbb P(\delta E_h/a>\epsilon)$ 趋零，便得 $E_h/E_1\to0$ 依概率。于是 $E_1/E\to1$。低壳均值 $m_1/\delta\to\infty$，高壳均值有界，给期望能量比的极限。由 (41.5)，谱差的均值为
$$
 \mathbb E(Z-\lambda_1E)=\sum_{\lambda_k>\lambda_1}
     \frac{\lambda_k-\lambda_1}{\beta(\lambda_k-\lambda_1)+\delta}.
$$
有限项逐项取极限，每项为 $1/\beta$，得到 (41.7)。证毕。

这与第三十八章的谱差判别形成呼应：当总能量趋大而谱差的典型大小保持有限，低壳占总能量的比例趋向一。这里证明的是不同 Gaussian 不变测度之间的参数极限，并不是证明某个固定 Euler 轨迹会把能量耗散到最低谱壳。

## 41.4　归一化低壳模式的方向仍然随机

低壳的模态具有相同的系数 $a_k=\delta/\lambda_1$，故低壳实坐标形成 $2m_1$ 维各向同性 Gaussian。其方向与总幅度独立（极坐标积分），方向均匀。更细地，用模式能量 $e_k=S_k/\lambda_1$，有各 $e_k$ 独立率 $\delta$ 指数，定义低壳内部比例 $P_k=e_k/E_1$。

**命题 41.4（低壳内部的随机分配）。** 对每个 $\delta>0$，向量 $(P_k)_{\lambda_k=\lambda_1}$ 在 $m_1$ 个比例之和为一的单纯形上均匀分布，且与 $E_1$ 独立。低壳支配的极限不会选定同一壳中的一个特定 Fourier 模态。

**证明。** 乘 $\delta$ 后各 $e_k$ 成为独立标准指数。将这些指数变量换成总和 $T$ 与比例向量 $p$，Jacobian 为 $T^{m_1-1}$，联合密度为 $e^{-T}T^{m_1-1}$ 乘均匀单纯形坐标测度。归一化后因子可分离，给比例均匀且独立于 $T=\delta E_1$；$m_1=1$ 时比例恒为一。证毕。

对方形环面、包含最低壳 $|k|^2=1$ 的两对波数 $(\pm1,0),(0,\pm1)$ 的截断，$m_1=2$。于是两种方向的低壳能量比例一个在 $[0,1]$ 上均匀，另一个为一减去它。虽然靠近边界时能量整体进入该壳，壳内方向仍有宏观随机性。

## 习题

<div data-mb-exercise="ch41-ex01">

**练习 41.1。** 在方形环面取 $\mathcal K$ 含 $|k|^2=1,2$ 两个完整谱壳且无其他波数。求 $m_1,m_2$、当 $\beta>0$ 时的归一化条件以及 $\mathbb E E$、$\mathbb E Z$。

</div>

<div data-mb-exercise="ch41-ex02">

**练习 41.2。** 证明当 $\alpha=0,\beta>0$ 时，所有半波数的 $S_k=|z_k|^2$ 具有同一指数律，但每个模态的动能期望随 $\lambda_k$ 改变。

</div>

<div data-mb-exercise="ch41-ex03">

**练习 41.3。** 在定理41.3 中，计算 $\operatorname{Var}(\delta E_1)$ 并核对它不会随 $\delta$ 趋零；解释这是否意味着 $\delta E_1$ 收敛到一个确定常数。

</div>

<div data-mb-exercise="ch41-ex04">

**练习 41.4。** 对方形环面最低壳的 $m_1=2$ 情形，求一个模式的低壳能量比例的均值、方差以及与另一个模式比例的协方差。

</div>

<div data-mb-exercise="ch41-ex05">

**练习 41.5。** 给定固定有限截断，证明 $\alpha+\beta\lambda_1$ 逼近零而 $\beta>0$ 固定时，$\mathbb E E$ 发散到无穷，但高壳涡量平方能期望 $\mathbb E Z_h$ 仍有有限极限。明确该结论为何不能自动推广到同时扩张无限多 Fourier 模态。

</div>
