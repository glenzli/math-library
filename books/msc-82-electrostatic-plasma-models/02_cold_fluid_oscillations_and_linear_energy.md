# 第二章　冷流体振荡与线性能量

上一章把移动组分放在热平衡里，求静电荷对外源的响应。现在让密度和速度随时间改变。一个略高于背景的负电荷密度会产生电场，电场再改变流速。密度与流速的反馈可以让扰动周期性地在电场和运动之间交换能量。

取一条周期直线，先设初速度为零，初始密度有一条余弦纹。只要电场满足 Poisson 约束，纹理和电场就不能独立指定。检验这种初态的演化，也能看出恢复力的符号和周期条件中的平均流各自起什么作用。

## 2.1 一个移动组分的流体方程

在 $\mathbb T=\mathbb R/(2\pi\mathbb Z)$ 上，沿用第一章的无量纲约定。令 $n(t,x)>0$、$u(t,x)$ 分别为移动组分的密度和流体速度，$E(t,x)$ 为一维电场。取 $E=-\partial_x\phi$，$\langle E\rangle=0$，正背景 $n_0>0$ 固定，且本章的动力学初始值问题没有外源电荷。模型为
$$
\begin{aligned}
\partial_t n+\partial_x(nu)&=0,\\
\partial_t u+u\partial_xu&=-E-\frac1n\partial_xp(n),\\
\partial_x E&=n_0-n.
\end{aligned}
$$
其中 $p(n)$ 是仅依赖密度的无量纲压力函数，在 $n_0$ 邻域二阶连续可微。电场方向按单位正电荷约定，移动组分带负电，所以加速度项为 $-E$。若取 $p$ 为常数，得到无压的冷流体模型。也可取 $p'(n_0)=c^2>0$，考察正的压力一阶修正。

平衡态为 $(n,u,E)=(n_0,0,0)$。写 $n=n_0+\varepsilon r$、$u=\varepsilon w$、$E=\varepsilon e$，只留 $\varepsilon$ 的一阶项。质点数通量为 $\varepsilon n_0 w+\varepsilon^2rw$，速度的非线性平流是 $\varepsilon^2 w\partial_x w$。当扰动及其一阶导数有界且 $|\varepsilon|$ 足够小时，$p'(n)/n$ 由 $p$ 的正则性和 $n_0>0$ 可展开为 $c^2/n_0+O(\varepsilon)$，其中 $c\ge0$。因而压力项的一阶部分为 $\varepsilon(c^2/n_0)\partial_x r$。所讨论的线性系统为
$$
\partial_t r+n_0\partial_xw=0,\qquad
\partial_t w=-e-\frac{c^2}{n_0}\partial_x r,\qquad
\partial_xe=-r,\quad \langle e\rangle=0.
$$
这些方程作为线性模型精确使用。若将其和原非线性模型比较，推导只给出光滑小扰动在固定状态附近的形式一阶方程。

## 2.2 电场的振荡方程

对 Poisson 约束取平均立即得到 $\langle r\rangle=0$。再对它取时间导数，由连续性方程，
$$
\partial_x(\partial_t e-n_0 w)=0.
$$
由于电场始终为零平均，便有 $\partial_t e=n_0(w-\langle w\rangle)$。对速度方程取平均，右侧两项均为零，故 $\langle w\rangle$ 恒定。它是空间均匀的速度分量，与零平均的电场分开。

**命题 2.1（振荡频率）。** 在线性模型中，电场满足
$$
\partial_t^2e+n_0e-c^2\partial_x^2e=0.
$$
第 $k\ne0$ 个 Fourier 模的角频率为 $\omega_k=\sqrt{n_0+c^2k^2}$。若初始密度扰动、初始速度为实三角多项式，且初始密度扰动为零平均，则存在一个全时的光滑周期解。它的非零电场模由标准振子方程给出，初始速度的平均值保持不变。

**证明。** 对 $\partial_t e=n_0(w-\langle w\rangle)$ 再求时间导数，代入速度方程并用 $r=-\partial_xe$，得到所述振荡方程。Fourier 代入把 $-\partial_x^2$ 变为 $k^2$，故 $\widehat e(k,t)$ 满足 $\partial_t^2\widehat e+(n_0+c^2 k^2)\widehat e=0$。对给定的三角多项式初态，令 $e(0)$ 为满足 $\partial_xe(0)=-r(0)$ 的零平均周期解，令 $\partial_t e(0)=n_0(w(0)-\langle w(0)\rangle)$。对有限个非零模用正弦和余弦函数解振子方程，并保持 $\widehat e(0,t)=0$。再令 $r=-\partial_xe$，$w=\langle w(0)\rangle+n_0^{-1}\partial_t e$ 成为候选解。由定义有连续性和 Poisson 等式，振荡方程给出原速度方程。这组函数光滑并取所给初值。$\square$

在冷模型中 $c=0$，所有非零模的频率都是 $\sqrt{n_0}$，称为本无量纲模型中的 Langmuir 频率。这里没有空间均匀的电场模。均匀的速度初值则保持匀速，由初始条件固定。

## 2.3 场能和动能之间的交换

**命题 2.2（线性能量）。** 对任意光滑周期线性解，
$$
\mathcal E(t)=\frac12\int_{\mathbb T}\left(n_0w^2+\frac{c^2}{n_0}r^2+e^2\right)\,\mathrm dx
$$
保持不变。在满足 Poisson 约束的实状态上，这个二次型的零点只有 $r=w=e=0$，所以同一初值的光滑周期线性解唯一。

**证明。** 连续性和速度方程给出流体部分的导数为
$$
-n_0\int_{\mathbb T}we\,\mathrm dx
-c^2\int_{\mathbb T}(w\partial_xr+r\partial_xw)\,\mathrm dx
=-n_0\int_{\mathbb T}we\,\mathrm dx.
$$
后一组项是整周期上的全导数积分。场能的导数为 $\int e\partial_te=n_0\int e(w-\langle w\rangle)=n_0\int ew$，因为 $e$ 为零平均。相加得到能量恒定。若能量为零，由 $n_0>0$ 可知连续的 $w,e$ 都为零，即使 $c=0$ 也如此。再用 $r=-\partial_x e$ 得 $r=0$。对同初值两解之差应用守恒式，其初始能量为零，得到唯一性。$\square$

以 $n_0=4$、$c=0$ 为例，初值为 $r(0,x)=a\cos2x$、$w(0,x)=0$。Poisson 约束给出 $e(0,x)=-(a/2)\sin2x$。令 $a$ 为实数，解为
$$
r(t,x)=a\cos2x\cos2t,\qquad
e(t,x)=-\frac a2\sin2x\cos2t,\qquad
w(t,x)=\frac a4\sin2x\sin2t.
$$
场能为 $(\pi a^2/8)\cos^2 2t$，动能为 $(\pi a^2/8)\sin^2 2t$。在 $t=\pi/4$，电场已经为零，而速度扰动携带初始的全部场能。经过下一个四分之一周期，电场恢复为原幅度、相反符号。守恒的总量来自耦合的两个方向，而不是各部分分别守恒。

## 练习

<div data-mb-exercise="plasma-fluid-zero-mode">

**练习 2.1.** 说明空间常量的非零初始密度扰动为何不能与周期电场相容。若 $r(0,x)=0$、$w(0,x)=w_*$ 为常数，求线性解，并解释它与冷模型的非零 Fourier 模有何区别。

</div>

<div data-mb-exercise="plasma-fluid-initial-velocity">

**练习 2.2.** 在冷模型中取 $n_0=1$，令 $r(0,x)=0$、$w(0,x)=b\cos3x$。求 $e,w,r$ 随时间的变化，并核对 Poisson 约束。

</div>

<div data-mb-exercise="plasma-fluid-pressure-dispersion">

**练习 2.3.** 取 $n_0=4$、$c=1$，初始密度扰动为 $a(\cos x+\cos2x)$，初始速度为零。求两个密度模的频率和 $r(t,x)$，并与相同数据在 $c=0$ 时的频率比较。

</div>

<div data-mb-exercise="plasma-fluid-isothermal-static">

**练习 2.4.** 在原流体动量方程中取 $p(n)=\theta n$（$\theta>0$），寻求 $u=0$ 的静态状态。只用动量方程、$E=-\partial_x\phi$ 和 $\langle n\rangle=n_0$，推导周期归一化的 Boltzmann 关系。

</div>

<div data-mb-exercise="plasma-fluid-force-sign">

**练习 2.5.** 在冷线性系统中把速度方程故意改成 $\partial_t w=+e$，其余方程和约束保持原式，取 $n_0=1$。从 $e(0,x)=\sin x$、$w(0,x)=\sin x$ 出发，取相容初始 $r$ 并给出一个指数增长解。指出原系统中哪一步能量抵消在此失效。

</div>
