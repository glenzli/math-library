# 第二十八章　没有碰撞，密度条纹为什么也能渐渐消失

在一圈闭合的长管里，许多粒子先挤在同一段，再各自以原速度滑行。如果只拍每段里有多少粒子的照片，过一段时间看起来会越来越均匀。但这个实验模型中没有碰撞、没有外力，粒子的速度从未变过；甚至只要同时看位置和速度，原本的条纹就没有真正消失。粒子走得有快有慢，只是使不同速度层上的条纹错开了相位。本章用精确解说明为什么平均密度会变平，为什么分布的范数却不减，以及怎样事先摆好相位，使原本不显眼的条纹在预定时刻重新出现。

## 28.1　把位置和速度保存在同一张相空间图中

设 $x\in\mathbb T=\mathbb R/(2\pi\mathbb Z)$，$v\in\mathbb R$，时间 $t\in\mathbb R$。不计碰撞和外力时，
$$
 \partial_t f+v\partial_x f=0,\qquad
 f(t,x,v)=f_{\mathrm{in}}(x-tv,v).
 \tag{28.1}
$$
后式来自特征线 $\dot x=v,\ \dot v=0$。$f$ 可以是粒子密度，也可以是围绕均匀态的小幅有符号扰动；本章是线性的，不使用任何 BGK 闭合。固定 $v$ 的平移保持 $dx$，所以对有限的 $L^p$ 范数有 $\|f(t)\|_p=\|f_{\mathrm{in}}\|_p$，对非负分布特别保持总质量。映射 $f_{\mathrm{in}}\mapsto f(t)$ 还有精确逆映射：把 $t$ 换成 $-t$。

令 $P_0f=\int_{\mathbb T}f(x,v)\,dx/(2\pi)$ 表示空间平均。取约定
$$
 f_k(t,v)=\int_{\mathbb T}e^{-ikx}f(t,x,v)\,\frac{dx}{2\pi},
 \qquad
 \widehat h(\eta)=\int_{\mathbb R}e^{-i\eta v}h(v)\,dv .
$$
由 (28.1)，
$$
 f_k(t,v)=e^{-iktv}f_{\mathrm{in},k}(v),\qquad
 \widehat{f_k}(t,\eta)=\widehat{f_{\mathrm{in},k}}(\eta+kt).
 \tag{28.2}
$$
这不是速度分布的范数往下掉，而是所有非零空间波数的速度 Fourier 图沿 $\eta$ 方向漂移。对于光滑数据，还可从相空间剪切本身微分：
$$
 \partial_v f(t,x,v)
  =(\partial_v f_{\mathrm{in}}-t\partial_x f_{\mathrm{in}})(x-tv,v).
 \tag{28.3}
$$
若两个初始偏导都在 $L^2$，则由换变量与三角不等式，$\|\partial_v f(t)\|_2/|t|\to\|\partial_x f_{\mathrm{in}}\|_2$。总量未损失，速度方向的结构却越叠越细。

## 28.2　弱极限、速度平均和初态的光滑性

**定理 28.1（严格无耗散下的弱混合）。** 若 $f_{\mathrm{in}}\in L^2(\mathbb T\times\mathbb R)$，则 $f(t)$ 在 $L^2$ 中弱趋于 $P_0 f_{\mathrm{in}}$（$|t|\to\infty$）。若 $f_{\mathrm{in}}\ne P_0f_{\mathrm{in}}$，则不强收敛。

**证明。** 在 $L^2$ 内积中用 $x$ 的 Fourier 级数与任意 $g\in L^2$ 配对。第 $k\neq0$ 项是 $\int e^{-iktv}f_{\mathrm{in},k}(v)\overline{g_k(v)}\,dv$。两个因子在 $L^2_v$，乘积在 $L^1_v$；Riemann–Lebesgue 引理使其随 $|t|\to\infty$ 趋零。先对有限多个 $k$ 求和，其余尾项由 Fourier 系数的 Cauchy–Schwarz 一致控制且任意小。零模不变，得到弱极限。另一方面从 (28.1)，$\|f(t)-P_0f_{\mathrm{in}}\|_2=\|f_{\mathrm{in}}-P_0f_{\mathrm{in}}\|_2$，除初态本来均匀外不可能强收敛。$\square$

速度积分是比任意 $L^2_v$ 测试函数更具体的观察，不可直接从弱收敛推出，因为常数 $1$ 不在 $L^2(\mathbb R_v)$。若初态相应的速度系数可积，空间密度 $\rho(t,x)=\int f(t,x,v)\,dv$ 的第 $k$ 个系数却能精确写出：
$$
 \rho_k(t)=\widehat{f_{\mathrm{in},k}}(kt).
 \tag{28.4}
$$
对 $k\neq0$，若 $f_{\mathrm{in},k}\in W^{j,1}(\mathbb R_v)$，对速度分部积分 $j$ 次（或用 Fourier 的弱导数公式）就有
$$
 |\rho_k(t)|\le(|kt|)^{-j}\,\|\partial_v^j f_{\mathrm{in},k}\|_1,\qquad t\ne0.
 \tag{28.5}
$$
不相干的速度层相消得多快，取决于初态速度谱，并没有与初态无关的固定「松弛率」。例如
$f_{\mathrm{in}}=M_\sigma(v)[1+\delta\cos(kx)]$，$k\ne0,\ |\delta|<1$，$M_\sigma$ 为零均值、方差 $\sigma^2$ 的归一化高斯，从 (28.4)
$$
 \rho(t,x)=1+\delta e^{-\sigma^2 k^2t^2/2}\cos(kx).
$$
若把 $M_\sigma$ 换成 $[-a,a]$ 上的均匀速度分布，衰减因子变成 $\sin(kat)/(kat)$，有振荡零点而且包络仅按 $1/|t|$ 衰减。

## 28.3　可以事先设计相位，让密度先消失再回来

取 $T>0$，初态改为 $M_\sigma(v)[1+\delta\cos(k(x+vT))]$。它仍是非负密度。输运后的位置边缘为
$$
 \rho(t,x)=1+\delta e^{-\sigma^2 k^2(t-T)^2/2}\cos(kx).
 \tag{28.6}
$$
当 $|k|T\sigma$ 大，初始条纹很小；到 $t=T$ 恰好重新对齐，密度条纹的相对幅度恰为 $\delta$，之后又散开。这里的重新对齐不是外力把粒子速度调到相同，也没有在 $T$ 时加任何控制；相位信息从一开始就在初态里。这个例子说明只凭密度看起来平滑，不能断言相空间的细结构都已经丢失。

第 29 章会在速度方向加一点扩散。它本身很弱，但 (28.3) 的细结构增长使其能在较短时间内真正降低非零空间模的范数。那时「密度投影里的相消」和「不可逆的范数衰减」就同时存在，不能再用倒转 (28.1) 完全复原。

## 习题

<div data-mb-exercise="ch28-ex01">

**28.1　往回走能不能找回原来的条纹。** 证明 $S(t)f(x,v)=f(x-tv,v)$ 满足 $S(t)S(s)=S(t+s)$，并说明它为何在 $L^2$ 上是酉的。若在 $T$ 时将全部速度瞬时反号，之后再自由行驶 $T$，最终分布与初态是什么关系？

</div>

<div data-mb-exercise="ch28-ex02">

**28.2　可见密度变小，但速度梯度可以变大。** 令单个非零空间模初态是 $f_{\mathrm{in},k}=M_\sigma$。独立计算 $\|\partial_v f_k(t)\|_2^2$ 和 $\rho_k(t)$，说明为何它们表面上的不同趋势并不矛盾。

</div>

<div data-mb-exercise="ch28-ex03">

**28.3　速度边缘从硬台阶变成尖顶，有什么变化。** 将零均值速度密度取为 $g_a(v)=a^{-1}(1-|v|/a)_+$。求 (28.4) 的衰减因子，并解释为什么它比区间均匀分布的 $1/|t|$ 包络多衰减一阶。

</div>

<div data-mb-exercise="ch28-ex04">

**28.4　怎样只量一段速度而仍然看到化平。** 对 $k\ne0$、$f_{\mathrm{in},k}\in L^2_v$ 和有限速度观测窗口 $[-R,R]$，证明 $\int_{-R}^R f_k(t,v)\,dv\to0$。再说明不能仅凭这个结论推出任意 $L^2_v$ 系数的全速度积分存在。

</div>

<div data-mb-exercise="ch28-ex05">

**28.5　谁能在预定时刻重新对齐。** 比较 $M_\sigma(v)[1+\delta\cos(k(x+vT))]$ 与 $M_\sigma(v)[1+\delta\cos(k(x-vT))]$，求它们现在的密度和两者在未来 $T$ 的密度。若 $\delta\ne0$ 且 $T>0$，这是否足以反驳「初始空间密度唯一决定后来空间密度」？

</div>

[查看习题解答](SOLUTIONS.md#第二十八章)
