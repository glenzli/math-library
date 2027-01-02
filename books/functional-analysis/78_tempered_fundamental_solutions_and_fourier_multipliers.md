# 第七十八章　用基本解响应一个点源，再用 Fourier 乘子确认唯一性

基本解是常系数线性微分方程的重要工具。通过与适当的源项卷积，可以构造非齐次方程的解。运用分布导数的跳跃公式可求出典型基本解，而 Fourier 乘子法可进一步确定相应方程在缓增分布空间中的存在性与唯一性。

## 78.1 一阶算子的因果基本解

称 $G$ 为微分算子 $L$ 的基本解，若在分布意义下 $LG=\delta_0$。对 $\lambda>0$、$D=d/dx$，令
$$
                 K_\lambda(x)=\mathbf1_{(0,\infty)}(x)e^{-\lambda x}.
$$
该函数在零点的右极限与左极限之差为一，两个半轴上的经典导数为 $-\lambda K_\lambda$。由 [第七十五章](75_distributions_test_functions_and_jump_derivatives.md) 的跳跃公式，
$$
             (D+\lambda)K_\lambda=\delta_0,\qquad
             \widehat K_\lambda(\xi)=\frac1{\lambda+i\xi}.
 \tag{78.1}
$$
第二式亦可直接对正半轴上的指数函数积分得到。由于 $K_\lambda$ 在负半轴上恒为零，它是因果基本解。函数 $r(\xi)=(\lambda+i\xi)^{-1}$ 满足 $r^{(k)}(\xi)=(-i)^k k!(\lambda+i\xi)^{-k-1}$，各阶导数均有界，故由 [上一章](77_schwartz_space_and_tempered_fourier_transform.md) 的乘子判据知其乘法保持 Schwartz 空间。若缓增分布满足 $(D+\lambda)T=0$，则 $(\lambda+i\xi)\widehat T=0$。对任意 $\varphi\in\mathcal S$，取测试函数 $r\varphi\in\mathcal S$，即得 $\widehat T(\varphi)=((\lambda+i\xi)\widehat T)(r\varphi)=0$。Fourier 变换的单射性给出 $T=0$。唯一性限于缓增分布；在通常分布中可加上齐次解 $ce^{-\lambda x}$（$c\ne0$ 时该函数所定义的分布并非缓增分布，可用习题77.5的反射情形检验）。

## 78.2 二阶正质量算子的指数核

令 $m>0$、$L=m^2-D^2$。定义
$$
                         G_m(x)=\frac1{2m}e^{-m|x|}.
 \tag{78.2}
$$
它在零点连续，故一阶分布导数没有点质量；经典一阶导数在零点的左、右极限分别为 $1/2,-1/2$，相应跳跃量为 $-1$。在两个半轴上 $G_m''=m^2G_m$，于是
$$
                D^2G_m=m^2G_m-\delta_0,\qquad LG_m=\delta_0.
 \tag{78.3}
$$
由 $\widehat{D^2 T}=-\xi^2\widehat T$，式（78.3）变为 $(m^2+\xi^2)\widehat G_m=1$。因 $m>0$，其倒数在实轴光滑且各阶导数至多多项式增长（反复求导所得有理函数的分母为 $(m^2+\xi^2)$ 的幂次），故可用该乘子在 Schwartz 测试函数上作除法，得到
$$
                           \widehat G_m(\xi)=\frac1{m^2+\xi^2}.
 \tag{78.4}
$$
式（78.4）亦可分别在两个半轴上直接积分求得。

**命题 78.1（强制项的解与范数）。** 若 $f\in\mathcal S(\mathbb R)$，则 $Lu=f$ 有唯一缓增分布解，且该解为 Schwartz 函数
$$
                              u=G_m*f .
$$
对于 $1\le p\le\infty$，有
$$
                         \|G_m*f\|_p\le m^{-2}\|f\|_p.
 \tag{78.5}
$$

**证明。** $G_m\in L^1$、$f\in\mathcal S\subset L^1$，卷积属于 $L^1$ 且连续（由 $f$ 的一致连续性和 $G_m$ 的可积性），Fubini 给 $\widehat{G_m*f}=\widehat G_m\,\widehat f$。式（78.4）的右侧作为乘子把 $\mathcal S$ 送回自身，因此 Fourier 反演适用并逐点识别 $G_m*f$ 为该 Schwartz 函数的逆变换；乘以 $m^2+\xi^2$ 后恰为 $\widehat f$，所以它确实解方程。若有两个缓增解，对差作 Fourier 变换，得到乘上 $m^2+\xi^2$ 后为零。由于可在 Schwartz 测试函数上除以 $m^2+\xi^2$，差的变换必零，给唯一性。

又 $G_m\ge0$ 且 $\int G_m=m^{-2}$。将该核归一化为概率密度，利用平移不改变 $L^p$ 范数这一性质，结合 Jensen 或 Minkowski，即得式（78.5）；$p=\infty$ 时可直接估计卷积积分。该估计仅依赖于核的总质量，不要求事先求得卷积的逐点表达式。

## 78.3 乘子在实轴有零时，不能对测试函数随意作除法

若算子改为 $D$，基本解 $H=\mathbf1_{(0,\infty)}$ 仍存在，但加上任意常数分布后仍为基本解。事实上若 $DT=0$ 于通常分布空间，对满足 $\int\varphi=0$ 的任意测试函数，令 $\psi(x)=\int_{-\infty}^x\varphi(t)\,dt$；由于被积函数具有紧支撑且总积分零，$\psi$ 光滑紧支撑，于是 $T(\varphi)=T(\psi')=-(DT)(\psi)=0$。固定 $\eta\in\mathcal D$ 满足 $\int\eta=1$，则任意 $\varphi$ 可写为 $\varphi=(\varphi-(\int\varphi)\eta)+(\int\varphi)\eta$，第一项积分为零，故 $T(\varphi)=c\int\varphi$，其中 $c=T(\eta)$。反之常数分布的导数为零。

因此 $D^2T=0$ 蕴含 $T$ 是仿射函数给出的分布：首先由上一结论知 $DT$ 是常数，再减去相应的 $cx$。例如 $-D^2$ 的一个基本解为 $-|x|/2$，加上任意仿射函数后仍为基本解。其 Fourier 乘子 $\xi^2$ 在零频率为零；与带正质量的 $m^2+\xi^2$ 相比，此时不能直接应用非消失乘子的除法论证。

## 习题

<div data-mb-exercise="ch78-ex01">

**78.1** 取 $\lambda=2$，用分布跳跃直接验证式（78.1），并计算 $K_2$ 的 $L^1$ 范数。再通过普通积分直接计算 Fourier 变换。

</div>

<div data-mb-exercise="ch78-ex02">

**78.2** 对 $m^2-D^2$，若源项为位于 $a$ 的单位点质量 $\delta_a$，写出唯一缓增解及其 Fourier 变换。核对平移因子的符号。

</div>

<div data-mb-exercise="ch78-ex03">

**78.3** 证明式（78.5）中的 $m^{-2}$ 即使将源项限制为 $f\in\mathcal S$ 仍为最佳常数。取值介于零与一、在 $[-R,R]$ 等于一、支撑在 $[-R-1,R+1]$ 的光滑 $f_R$，在距区间端点固定距离的内部子区间上估计卷积。

</div>

<div data-mb-exercise="ch78-ex04">

**78.4** 求 $Du=\delta_0$ 和 $-D^2u=\delta_0$ 的全体分布解。若额外要求在负半轴上为零，确定满足该条件的解。

</div>

<div data-mb-exercise="ch78-ex05">

**78.5** 求 $(m^2-D^2)u=\delta'_0$ 的唯一缓增解，分别写出它的分段函数表示和 Fourier 变换。计算解在零点的跳跃量，并比较式（78.3）中 $G_m$ 的连续性。

</div>

[本章习题解答](SOLUTIONS.md#第七十八章)
