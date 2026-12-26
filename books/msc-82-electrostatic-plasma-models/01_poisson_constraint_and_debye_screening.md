# 第一章　Poisson 约束、场能与 Debye 屏蔽

静电问题里，同一个正的外加电荷分布，在能移动的负电荷出现以后，远处的电势可以衰减得更快。要算出差异，需要同时问两个问题。给定总电荷，电势怎样由 Poisson 方程确定？给定电势，移动组分又会怎样改变总电荷？

空间边界也会影响答案。在周期盒内，常量电荷没有可以通过边界流出的电通量。换成全空间，零电势可以定在无穷远处。这两种问题的低频条件不同，线性屏蔽不能替代其中任何一个边界条件。

## 1.1 周期静电场从电荷的零平均开始

全册采用无量纲模型。移动组分的单粒子电荷取 $-1$，质量和 Poisson 方程中的介电系数都取 $1$。固定正背景电荷密度为 $n_0>0$。令 $n$ 为移动组分的数密度，$\rho_{\rm ext}$ 为给定的外源电荷密度，则总电荷密度是 $\rho=n_0-n+\rho_{\rm ext}$。电场取为势的负梯度
$$
\mathbf E=-\nabla\phi,\qquad \nabla\cdot\mathbf E=\rho,
\qquad -\Delta\phi=\rho.
$$

先取周期区域 $\mathbb T^d=(\mathbb R/(2\pi\mathbb Z))^d$，$d\ge1$，电势为周期函数。用 $\langle f\rangle=(2\pi)^{-d}\int_{\mathbb T^d}f(x)\,\mathrm dx$ 记平均，用 $\widehat f(k)=\langle f(x)\mathrm e^{-\mathrm i k\cdot x}\rangle$ 记 $k\in\mathbb Z^d$ 的 Fourier 系数。将 $\langle\phi\rangle$ 定为零，从而固定势的常数自由度。

**命题 1.1（周期 Poisson 方程）。** 对任意光滑实周期电荷 $\rho$，存在光滑周期电势解的充要条件是 $\langle\rho\rangle=0$。零平均解唯一，且
$$
\widehat\phi(0)=0,\qquad
\widehat\phi(k)=\frac{\widehat\rho(k)}{|k|^2}\quad(k\ne0).
$$
该电场的能量为
$$
\mathcal U=\frac12\int_{\mathbb T^d}|\mathbf E|^2\,\mathrm dx
=\frac12\int_{\mathbb T^d}\rho\phi\,\mathrm dx\ge0,
$$
并且 $\mathcal U=0$ 当且仅当 $\rho=0$。

**证明。** 对 Poisson 方程积分，周期意味着各坐标方向的边界项相消，故 $\int\rho=0$。为构造解，逐个非零模按所给公式定义系数。光滑性使 $\widehat\rho(k)$ 衰减快于任意反幂。具体地，重复对周期 Fourier 积分分部积分，得到 $(1+|k|^2)^m\widehat\rho(k)=\widehat{(1-\Delta)^m\rho}(k)$，右端对 $k$ 有界。取足够大的 $m$ 即可使构造的级数及任意给定次数的导数级数绝对一致收敛，逐项计算得 $-\Delta\phi=\rho$。实电荷的共轭对称性使 $\phi$ 为实函数。

周期积分分部给出 $\int \phi(-\Delta\phi)=\int |\nabla\phi|^2$，得到能量公式。若能量为零，连续的 $\nabla\phi$ 处处为零，故 $\rho=0$。对两个同源电势之差用这个等式，得到两解的差为常数。若都取零平均，差为零。反之零电荷的零平均解为零，场能也为零。$\square$

## 1.2 热响应使算子多出一项

考虑静态 Boltzmann 响应。令 $\theta>0$ 为无量纲温度参数。由于移动组分的电势能为 $-\phi$，在全空间以无穷远处的 $\phi=0$ 为参照时，模型取 $n=n_0\exp(\phi/\theta)$。若 $\|\phi/\theta\|_\infty\le\eta\le1$，Taylor 定理给出
$$
\left|n-n_0-\frac{n_0}{\theta}\phi\right|
\le\frac{n_0\mathrm e^\eta}{2}\eta^2.
$$
记 $\kappa^2=n_0/\theta$，保留一阶项得到线性屏蔽方程
$$
(-\Delta+\kappa^2)\phi=\rho_{\rm ext}.
$$
$\kappa^{-1}$ 是这一无量纲模型的 Debye 长度。下面求解的是线性方程本身，误差界说明它在小势强条件下怎样从热响应得到。

在周期盒中，若移动组分总数固定为 $(2\pi)^d n_0$，就用归一化的 Boltzmann 响应
$$
n=n_0\frac{\exp(\phi/\theta)}{\langle\exp(\phi/\theta)\rangle}.
$$
它在 $\phi$ 加常数后取同样的值，且 $\langle n\rangle=n_0$。选择 $\langle\phi\rangle=0$ 后，令 $s=\phi/\theta$、$r=\mathrm e^s-1-s$。当 $\|s\|_\infty\le\eta\le1$，有 $0\le r\le\mathrm e^\eta\eta^2/2$。此时
$$
\frac{n}{n_0}-1-s=\frac{r-(1+s)\langle r\rangle}{1+\langle r\rangle},
$$
故其绝对值至多为 $3\mathrm e^\eta\eta^2/2$。一阶方程仍是 $(-\Delta+\kappa^2)\phi=\rho_{\rm ext}$，但它用在零平均势和零平均外源上。若外源有非零均值，固定总数的周期 Poisson 方程本身便不相容。把无约束线性算子的常量解 $\langle\rho_{\rm ext}\rangle/\kappa^2$ 当作周期盒的电势会遗漏这一总数约束。

对允许的每个非零模，响应为 $\widehat\phi(k)=\widehat\rho_{\rm ext}(k)/(|k|^2+\kappa^2)$。例如在 $d=1$、$\kappa^2=4$ 时，取 $\rho_{\rm ext}=(\cos x+\cos2x)/10$，可得
$$
\phi(x)=\frac{\cos x}{50}+\frac{\cos2x}{80}.
$$
与同外源的无屏蔽 Poisson 解相比，两个电势系数分别保留了原值的 $1/5$、$1/2$。若取 $n_0=2$、$\theta=1/2$，该线性解的 $|\phi|/\theta$ 至多为 $13/200$，可用上面的 Taylor 界核对这组数据对应的小势条件。

## 1.3 全空间中屏蔽核的远尾

在三维全空间 $\mathbb R^3$，以 $\phi(x)\to0$（$|x|\to\infty$）为边界条件。对 $r=|x|>0$，定义
$$
G_\kappa(x)=\frac{\mathrm e^{-\kappa r}}{4\pi r}.
$$
在 $r>0$，直接求导给出 $(r^2G_\kappa')'=\kappa^2r^2G_\kappa$，而球面的负法向导数通量为
$$
-4\pi r^2G_\kappa'(r)=(1+\kappa r)\mathrm e^{-\kappa r}\longrightarrow1\qquad(r\to0^+).
$$
因此 $(-\Delta+\kappa^2)G_\kappa=\delta_0$ 在分布意义下成立。具体地，用任意光滑紧支撑试验函数 $\chi$，在 $r>\epsilon$ 上用 Green 公式。外域的内球面法向量指向球心，所得边界积分为 $\int_{r=\epsilon}(\chi\partial_{\mathbf n}G_\kappa-G_\kappa\partial_{\mathbf n}\chi)\,\mathrm dS$。第一项由通量极限趋向 $\chi(0)$，第二项的绝对值为 $O(\epsilon)$。体积分的极限存在，因为 $G_\kappa$ 在原点附近可积。这就给出分布等式。

对任意光滑紧支撑外源，卷积 $\phi=G_\kappa*\rho_{\rm ext}$ 是光滑解，导数可转到紧支撑的外源上，分布等式给出点态方程。由核在无穷远衰减且外源紧支撑，$\phi$ 在无穷远趋零。若两个这样的实经典解之差 $w$ 非零并有正值，由远处衰减，$w$ 必在有限处达到正最大值，此处 $-\Delta w+\kappa^2w>0$，与齐次方程矛盾。若 $w$ 取负值，把这个论证用于 $-w$。故指定的全空间解唯一。

与无屏蔽的 $1/(4\pi r)$ 核相比，屏蔽核多出 $\mathrm e^{-\kappa r}$，给出远处电势的额外衰减。点源核是线性方程的 Green 核，在原点有奇异性。若要把它用于比较线性模型与热响应，需要在小势条件成立的位置比较。

## 练习

<div data-mb-exercise="plasma-poisson-mean-and-energy">

**练习 1.1.** 在 $\mathbb T$ 上取总电荷 $\rho=3+8\cos2x$。解释为何周期电势不存在。去掉常量项后，求零平均电势、静电场和场能 $\mathcal U$。

</div>

<div data-mb-exercise="plasma-boltzmann-normalization">

**练习 1.2.** 对周期归一化的 Boltzmann 响应，证明当电势加上任意实常数时，$n$ 不变。取 $\phi(x)=a\cos x$，求 $\partial_a n|_{a=0}$，并核对其空间平均。

</div>

<div data-mb-exercise="plasma-linear-periodic-response">

**练习 1.3.** 在 $\mathbb T$ 上取 $\kappa^2=3$、$\rho_{\rm ext}=\tfrac1{10}\cos2x$。求线性屏蔽解的势、场、诱导电荷 $-\kappa^2\phi$，并逐点核对场的散度等于总电荷。

</div>

<div data-mb-exercise="plasma-screened-radial-flux">

**练习 1.4.** 对单位点源的线性屏蔽核 $G_\kappa$，求径向电场以及半径为 $r$ 的球面总电通量，给出通量在 $r\to0^+$ 和 $r\to\infty$ 的极限。

</div>

<div data-mb-exercise="plasma-screening-integral-charge">

**练习 1.5.** 在三维全空间，计算 $\int_{\mathbb R^3}G_\kappa(x)\,\mathrm dx$。令外源光滑且紧支撑，证明线性解中的诱导电荷 $-\kappa^2\phi$ 的总量恰为外源总电荷的相反数。外源总量非零的情形能否照搬到固定移动粒子总数的周期盒？

</div>
