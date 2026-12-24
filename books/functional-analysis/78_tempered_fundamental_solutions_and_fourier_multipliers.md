# 第七十八章　用基本解响应一个点源，再用 Fourier 乘子确认唯一性

若知道一个线性、平移不变的算子怎样响应一个点源，便可把许多分布在各处的源叠加起来求解。点源令解的函数值或导数出现跳跃，分布导数正好把这部分质量接上。另一方面，在缓增分布中，常系数微分可以化成 Fourier 乘法；只要乘子的倒数在实频率上足够规整，就能从另一条路证明没有被漏掉的齐次解。

## 78.1 一阶算子的因果基本解

称 $G$ 为微分算子 $L$ 的基本解，若在分布意义下 $LG=\delta_0$。对 $\lambda>0$、$D=d/dx$，令
$$
                 K_\lambda(x)=\mathbf1_{(0,\infty)}(x)e^{-\lambda x}.
$$
它在零点从零跳到一，两个半轴上的经典导数为 $-\lambda K_\lambda$。由 [第七十五章](75_distributions_test_functions_and_jump_derivatives.md) 的跳跃公式，
$$
             (D+\lambda)K_\lambda=\delta_0,\qquad
             \widehat K_\lambda(\xi)=\frac1{\lambda+i\xi}.
 \tag{78.1}
$$
第二式也可直接对正半轴的指数函数积分得到。这里基本解在负时间严格为零，体现了先有点源、后有响应的方向。$\lambda+i\xi$ 在实轴不为零，除以它是 Schwartz 空间上的连续乘法：其倒数的各阶导数光滑且有多项式界，由 [上一章](77_schwartz_space_and_tempered_fourier_transform.md) 的乘子判据即可。因此若某个缓增分布满足 $(D+\lambda)T=0$，再变换并对每个测试函数除以这个乘子，可得 $\widehat T=0$、$T=0$。这个唯一性是在缓增分布类中成立。

## 78.2 二阶正质量算子的指数核

令 $m>0$、$L=m^2-D^2$。定义
$$
                         G_m(x)=\frac1{2m}e^{-m|x|}.
 \tag{78.2}
$$
它在零点连续，故一阶分布导数没有点质量；而经典一阶导数在零点的左、右极限分别为 $1/2,-1/2$，跳跃为 $-1$。在两个半轴上 $G_m''=m^2G_m$，于是
$$
                D^2G_m=m^2G_m-\delta_0,\qquad LG_m=\delta_0.
 \tag{78.3}
$$
从 Fourier 公式 $\widehat{D^2 T}=-\xi^2\widehat T$ 得
$$
                           \widehat G_m(\xi)=\frac1{m^2+\xi^2}.
 \tag{78.4}
$$
也可以拆成正负两个半轴直接积分，结果吻合。

**命题 78.1（强制项的解与范数）。** 若 $f\in\mathcal S(\mathbb R)$，则 $Lu=f$ 有唯一缓增分布解，且该解为 Schwartz 函数
$$
                              u=G_m*f .
$$
对于 $1\le p\le\infty$，有
$$
                         \|G_m*f\|_p\le m^{-2}\|f\|_p.
 \tag{78.5}
$$

**证明。** $G_m\in L^1$、$f\in\mathcal S$，Fubini 给 $\widehat{G_m*f}=\widehat G_m\,\widehat f$。式（78.4）的右侧作为乘子把 $\mathcal S$ 送回自身，因此反演后得到 Schwartz 解。若有两个缓增解，对差作 Fourier 变换，得到乘上 $m^2+\xi^2$ 后为零。由于可在 Schwartz 测试函数上除以 $m^2+\xi^2$，差的变换必零，给唯一性。

又 $G_m\ge0$ 且 $\int G_m=m^{-2}$。将它归一成概率密度，用平移保持 $L^p$ 范数，再用 Jensen 或 Minkowski，即得式（78.5）；$p=\infty$ 时直接在卷积积分中估计。核的绝对质量是稳定界的来源，不必先逐点求出卷积。

## 78.3 乘子在实轴有零时，不能对测试函数随意作除法

若算子改为 $D$，基本解 $H=\mathbf1_{(0,\infty)}$ 仍存在，却可给它加任意常数。事实上，任何分布满足 $DT=0$ 都是常数分布：若测试函数 $\varphi$ 的积分为零，其从 $-\infty$ 积出的原函数仍然紧支撑，记为 $\psi$。于是 $T(\varphi)=T(\psi')=-(DT)(\psi)=0$。任取一个积分为一的测试函数并把每个测试减去合适的倍数，便得 $T(\varphi)=c\int\varphi$。

因此 $D^2T=0$ 蕴含 $T$ 是仿射函数给出的分布：先知 $DT$ 是常数，再减去相应的 $cx$。例如 $-D^2$ 的一个基本解为 $-|x|/2$，它同样能加任意仿射函数。其 Fourier 乘子 $\xi^2$ 在零频率为零；与带正质量的 $m^2+\xi^2$ 相比，这时的障碍不是书写上的负号，而是实轴上的确发生了零点。

## 习题

<div data-mb-exercise="ch78-ex01">

**78.1** 取 $\lambda=2$，用分布跳跃直接验证式（78.1），并计算 $K_2$ 的 $L^1$ 范数。若用普通积分直接求 Fourier 变换，会得到什么？

</div>

<div data-mb-exercise="ch78-ex02">

**78.2** 对 $m^2-D^2$，若源是平移到 $a$ 的单位点质量 $\delta_a$，写出唯一缓增解及其 Fourier 变换。检查平移因子的符号。

</div>

<div data-mb-exercise="ch78-ex03">

**78.3** 证明式（78.5）中的 $m^{-2}$ 即使限制在 $f\in\mathcal S$ 也不能统一改小。取值介于零与一、在 $[-R,R]$ 等于一、支撑在 $[-R-1,R+1]$ 的光滑 $f_R$，在离两端固定距离的内部估计卷积。

</div>

<div data-mb-exercise="ch78-ex04">

**78.4** 求 $Du=\delta_0$ 和 $-D^2u=\delta_0$ 的全体分布解。若额外要求在负半轴上为零，哪些齐次项还可以留下？

</div>

<div data-mb-exercise="ch78-ex05">

**78.5** 求 $(m^2-D^2)u=\delta'_0$ 的唯一缓增解，分别写出它作为分段函数、以及它的 Fourier 变换。解在零点有跳跃吗？与式（78.3）中 $G_m$ 的连续性有何不同？

</div>

[本章习题解答](SOLUTIONS.md#第七十八章)
