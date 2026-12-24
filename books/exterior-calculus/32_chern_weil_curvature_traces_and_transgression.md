# 第三十二章　联络可以换，曲率的迹怎么还代表同一个类

换一组局部标架，曲率矩阵的各个分量会变；即使标架不换，选另一套联络也会真正改变曲率。要问向量丛自身留下什么，就不能把某个曲率分量当作全局量。本章从矩阵值微分形式的符号出发，证明曲率幂的迹可以拼成闭形式，再把两个联络之间的差写成一个显式外微分。圆球的线丛例子会显示，这留下来的量不一定为零。

## 32.1 换标架以后，矩阵形式怎样相乘

设 $E$ 是光滑复向量丛，局部标架下联络写成 $\nabla=d+A$，其中 $A$ 是矩阵值一形式。矩阵形式的乘积同时使用矩阵乘法与楔积，例如
$$
(A\wedge B)_{ij}=\sum_\ell A_{i\ell}\wedge B_{\ell j}.
$$
曲率由 $\nabla^2$ 读出，局部矩阵是 $F=dA+A\wedge A$。若新标架为原标架右乘 $g$，则作用在新坐标列向量上的联络矩阵为
$$
A^g=g^{-1}Ag+g^{-1}dg,\qquad F^g=g^{-1}Fg .
\tag{32.1}
$$
第一式由对标架和系数分别求导得到；第二式也可直接将 $(\nabla^g)^2=g^{-1}\nabla^2g$ 作用到局部截面得到。也就是说，$A$ 本身并非张量，但 $F$ 是。

若 $\alpha,\beta$ 次数为 $p,q$，矩阵指标互换和标量形式的楔积符号给出
$$
\operatorname{tr}(\alpha\wedge\beta)=(-1)^{pq}\operatorname{tr}(\beta\wedge\alpha).
\tag{32.2}
$$
因此矩阵值形式上的协变外微分 $D_A\alpha=d\alpha+A\wedge\alpha-(-1)^p\alpha\wedge A$ 满足 $\operatorname{tr}(D_A\alpha)=d\operatorname{tr}(\alpha)$。它是带次数符号的导子，这从乘积法则直接可验。

## 32.2 Bianchi 恒等式和两个联络之间的桥

**命题 32.1。** 对每个 $k\ge1$，$\operatorname{tr}(F^k)$ 是全局闭 $2k$ 形式。这里 $F^k$ 表示矩阵值楔积重复 $k$ 次。

**证明。** (32.1) 说明在重叠的两套标架中，$F^k$ 共轭变化，所以取迹后相合。展开 $D_AF=dF+A\wedge F-F\wedge A$，用 $d^2=0$ 与 $F=dA+A^2$，其中含 $dA$ 的两对项抵消，两个 $A^3$ 也抵消，故 $D_AF=0$。这就是 Bianchi 恒等式。协变乘积法则给 $D_A(F^k)=0$；取迹即得到闭性。

**定理 32.2（迹形式的 Chern–Weil 传递）。** 设 $\nabla_0,\nabla_1$ 是同一个丛的两个联络，$B=\nabla_1-\nabla_0$，$F_t$ 是联络 $\nabla_t=\nabla_0+tB$ 的曲率。则
$$
\operatorname{tr}(F_1^k)-\operatorname{tr}(F_0^k)
=d\left(k\int_0^1\operatorname{tr}(B\wedge F_t^{k-1})\,dt\right).
\tag{32.3}
$$
特别地，$\operatorname{tr}(F^k)$ 的 de Rham 类只依赖向量丛，不依赖联络的选择。

**证明。** 联络之差按共轭变换，因此 $B$ 是全局的 $\operatorname{End}(E)$ 值一形式，积分在换标架后仍能拼合。局部微分 $F_t$ 得 $\dot F_t=dB+A_t\wedge B+B\wedge A_t=D_{A_t}B$。取迹时，曲率的次数为偶数，循环挪动每个微分项没有符号，所以
$$
\frac d{dt}\operatorname{tr}(F_t^k)
=k\operatorname{tr}(D_{A_t}B\wedge F_t^{k-1})
=k\,d\operatorname{tr}(B\wedge F_t^{k-1}).
$$
第二个等号使用 Bianchi 恒等式和 (32.2)。对 $t$ 积分即可。两边都是全局形式，即使任何单独一片上的 $A_t$ 都不能拼成全局矩阵。

## 32.3 线丛的曲率积分只读赤道绕数

以北半球边界的定向参数化 $S^2$ 赤道。若南标架等于北标架乘 $g:S^1\to U(1)$，则在赤道有 $A_S=A_N+g^{-1}dg$，线丛的曲率为 $dA_N,dA_S$。分别用 Stokes，两半球的边界方向相反，故
$$
\frac{i}{2\pi}\int_{S^2} F
=\frac{i}{2\pi}\int_{S^1}(A_N-A_S)
=-\frac{i}{2\pi}\int_{S^1}g^{-1}dg
=\operatorname{wind}(g).
\tag{32.4}
$$
这里选定了换框方向和赤道定向；若换用逆过渡函数，右端符号也要换。这个例子把局部曲率的全局积分变成了一个拓扑整数。另一种情况是丛本身平凡，所有迹形式的上同调类为零，仍可进一步追问等式 (32.3) 右侧的原始形式在换标架后如何改变。

## 习题

[查看本章题解](SOLUTIONS.md#第三十二章)

<div data-mb-exercise="ch32-ex01">

**练习 32.1。** 为什么 $\operatorname{tr}(A\wedge A)=0$，却不能断言 $A\wedge A=0$？给出一个 $2\times2$ 矩阵值一形式的显式例子。

</div>

<div data-mb-exercise="ch32-ex02">

**练习 32.2。** 把 $D_AF$ 完全展开，分别核对含 $dA$ 的项与含 $A^3$ 的项的符号。再写出 $k=1$ 时 (32.3) 的原始形式。

</div>

<div data-mb-exercise="ch32-ex03">

**练习 32.3。** 在 $S^2\times S^2$ 上，把两因子上曲率积分非零的线丛分别拉回，再做直和。比较 $\operatorname{tr}(F^2)$ 和 $(\operatorname{tr}F)^2$，说明两种操作为什么不能互换。

</div>

<div data-mb-exercise="ch32-ex04">

**练习 32.4。** 球面以余纬 $\theta$ 与经度 $\varphi$ 参数化。给定整数 $m$，取北、南联络形式 $A_N=im(\cos\theta-1)d\varphi/2$、$A_S=im(\cos\theta+1)d\varphi/2$。核查它们分别在对应的极点光滑，找出赤道过渡函数，并计算 (32.4)。

</div>

<div data-mb-exercise="ch32-ex05">

**练习 32.5。** 对秩 $s$ 的复向量丛，将一个联络改为 $\nabla'=\nabla+aI$，其中 $a$ 为全局标量一形式。求 $F'$，并用不经过路径积分的方式为 $\operatorname{tr}(F'^2)-\operatorname{tr}(F^2)$ 写一个全局原始形式。

</div>
