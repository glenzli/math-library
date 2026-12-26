# 第二章　均匀态的 Bogoliubov 色散

在正密度的均匀背景上，可以叠加一个很小的余弦形起伏，观察它在密度和相位之间怎样转换。长波的频率接近波数的一次函数，短波却会接近自由 Schrödinger 波的平方律。两个尺度的差异可以从同一组二元线性方程直接算出。

本章先在随背景转动的坐标中写复扰动，再逐个空间模式计算频率。这样也能检验零波数和吸引型背景。零波数允许均匀密度略变，吸引型的某些非零模式则能线性指数增长。

## 2.1 在旋转坐标中展开复扰动

给定背景密度 $\rho_0>0$，记 $\mu=g\rho_0$。原方程有均匀解 $\psi_0(t)=\sqrt{\rho_0}\,\mathrm e^{-\mathrm i\mu t}$。在它附近写
$$
\psi=\mathrm e^{-\mathrm i\mu t}\bigl(\sqrt{\rho_0}+\varepsilon(a+\mathrm i b)\bigr)
$$
以提取实函数 $a,b$ 的一阶方程。令 $z=\sqrt{\rho_0}+\varepsilon(a+\mathrm i b)$，则旋转坐标中的方程是 $\mathrm i\partial_t z=-\Delta z/2+(g|z|^2-\mu)z$。逐点展开
$$
|z|^2=\rho_0+2\varepsilon\sqrt{\rho_0}a+\varepsilon^2(a^2+b^2),\qquad
(g|z|^2-\mu)z=2\varepsilon g\rho_0a+O(\varepsilon^2).
$$
取 $\varepsilon$ 的系数，实部给出 $-\partial_t b=-\Delta a/2+2\mu a$，虚部给出 $\partial_t a=-\Delta b/2$。因此线性方程为
$$
\partial_t a=-\tfrac12\Delta b,\qquad
\partial_t b=\tfrac12\Delta a-2\mu a .
$$
这里 $a$ 产生一阶密度变化 $2\sqrt{\rho_0}a$，$b$ 产生相对于旋转背景的一阶相位变化 $b/\sqrt{\rho_0}$。以下的时间演化结果均针对这个线性系统。

## 2.2 每个空间模式的频率

在 $\mathbb R^d$ 上取实空间模式 $f_k(x)=\cos(k\cdot x)$，也可取 $\sin(k\cdot x)$（非零时），其中 $k\in\mathbb R^d$。它满足 $\Delta f_k=-|k|^2 f_k$。记 $q=|k|$、$A=q^2/2$、$B=A+2\mu$，令 $a=u(t)f_k$、$b=w(t)f_k$。对这些模式，所谓色散关系是时间频率 $\omega$ 和 $k$ 的关系。若取周期边长 $2\pi$，则只能取整数波矢，低波数极限在下面以全空间的连续波数解释。

**命题 2.1（Bogoliubov 色散）。** 模式振幅满足
$$
\frac d{dt}\begin{pmatrix} u\\w\end{pmatrix}
=\begin{pmatrix}0&A\\-B&0\end{pmatrix}\begin{pmatrix}u\\w\end{pmatrix},\qquad
\omega_k^2=AB=g\rho_0q^2+\tfrac14q^4 .
$$
若 $g>0$ 且 $q>0$，振幅为频率 $\omega_k=\sqrt{AB}$ 的振荡，且
$$
\lim_{q\to0^+}\frac{\omega_k}{q}=\sqrt{g\rho_0},
\qquad
\lim_{q\to\infty}\left(\omega_k-\frac{q^2}{2}\right)=g\rho_0 .
$$
若 $g<0$ 且 $0<q<2\sqrt{|g|\rho_0}$，则存在线性增长模式，指数速率为 $\sqrt{-AB}$。

**证明。** 代入 $\Delta f_k=-q^2 f_k$ 得到所写的矩阵。该矩阵的平方为 $-AB I$，所以特征增长率 $\lambda$ 满足 $\lambda^2=-AB$。当 $q>0$ 时，$A>0$，可以用 $w=u'/A$ 重构另一分量。若 $AB>0$，方程 $u''+ABu=0$ 给出振荡。若 $AB<0$，令 $\sigma=\sqrt{-AB}$，取 $u=\mathrm e^{\sigma t}$、$w=(\sigma/A)\mathrm e^{\sigma t}$。吸引情形的区间来自 $A+2\mu<0$。排斥情形的低波数极限来自
$$
\omega_k/q=\sqrt{\mu+q^2/4}.
$$
高波数时用 $\omega_k-A=2\mu/(\sqrt{1+2\mu/A}+1)$，取 $A\to\infty$ 即得结论。$\square$

排斥型的低波数极限 $\sqrt{g\rho_0}$ 称为这个模型的声速。$g=0$ 时对每个非零模式恒有 $\omega_k=q^2/2$。吸引型在临界波数 $q=2\sqrt{|g|\rho_0}$ 上有 $B=0$，于是 $w$ 恒定，$u(t)=u(0)+Aw(0)t$。零波数则给 $A=0$，$u(t)=u(0)$、$w(t)=w(0)-2\mu u(0)t$。改变均匀解的密度会改变它的相位转速，零波数的线性项正与此有关。

## 2.3 一个振荡模式和一个增长模式

取一维 $g=\rho_0=1$，初始扰动 $a(0,x)=\cos(2x)$、$b(0,x)=0$。有 $A=2$、$B=4$，所以 $u''=-8u$，由初值与 $w=u'/2$ 得
$$
a(t,x)=\cos(2x)\cos(2\sqrt2\,t),\qquad
b(t,x)=-\sqrt2\cos(2x)\sin(2\sqrt2\,t).
$$
当 $t=\pi/(4\sqrt2)$，一阶密度扰动恰好过零，这时相位扰动的振幅取最大绝对值。

如果改取 $g=-1$、$\rho_0=1$、$k=1$，则 $A=1/2$、$B=-3/2$，从而 $AB=-3/4$。用向量 $(1,\sqrt3)$ 作初值，有
$$
a(t,x)=\mathrm e^{(\sqrt3/2)t}\cos x,\qquad
b(t,x)=\sqrt3\,\mathrm e^{(\sqrt3/2)t}\cos x .
$$
这给出了均匀背景并不总产生振荡的反例。当增长使扰动的幅度接近背景值时，原方程中略去的高阶项就需要重新计入。

## 练习

<div data-mb-exercise="superfluid-linear-acoustic-from-density">

**练习 2.1.** 对第一章的正密度方程在 $\rho=\rho_0$、$v=0$ 处线性化，记密度与速度的一阶系数为 $r$、$V$。消去 $V$ 得到只含 $r$ 的方程，并代入模式 $r=u(t)\cos(k\cdot x)$ 核对色散关系。

</div>

<div data-mb-exercise="superfluid-mode-positive-invariant">

**练习 2.2.** 对 $q>0$ 的实模式证明 $Bu^2+Aw^2$ 沿线性系统守恒。排斥型时据此给出 $|u(t)|$、$|w(t)|$ 的上界。对吸引型增长区间的增长特征向量求该二次量的值，解释该守恒量如何容许增长。

</div>

<div data-mb-exercise="superfluid-critical-attractive-mode">

**练习 2.3.** 取 $g=-2$、$\rho_0=1$、$q=2\sqrt2$。求初值 $(u(0),w(0))=(0,1)$ 对应的振幅。为何只写 $\omega_k=0$ 不能推出模式恒定？

</div>

<div data-mb-exercise="superfluid-zero-frequency-density-drift">

**练习 2.4.** 对均匀解族 $\psi_\rho(t)=\sqrt{\rho}\,\mathrm e^{-\mathrm i g\rho t}$，固定 $\rho_0>0$，求 $\rho=\rho_0+\varepsilon d$ 时旋转坐标的一阶实部与虚部，其中 $d$ 为实常数。与本章零波数方程比较。

</div>

<div data-mb-exercise="superfluid-periodic-attractive-band">

**练习 2.5.** 在 $2\pi$ 周期的一维空间上，取 $g=-1$、$\rho_0=2$。列出所有带有指数增长解的整数波数，并求它们各自的增长速率和最大增长速率。把零波数和最小的两个正波数均代入模式方程检查。

</div>
