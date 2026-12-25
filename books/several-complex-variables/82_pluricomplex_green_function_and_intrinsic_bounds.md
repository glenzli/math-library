# 第八十二章　多复 Green 函数：以对数奇点比较解析圆盘

除了让解析圆盘直接比较两点的距离，还可以先把其中一点变成一个对数极点，再问整个域内允许多大的负多重次调和函数。在一维圆盘里，这个极值就是圆盘自同构模长的对数；在高维里，它同时受到全纯试验函数的下界和解析圆盘的上界控制。若两种界相遇，就能不求解偏微分方程便写出极值函数。

## 82.1　对数奇点的极值族

设 $D\subset\mathbb C^n$ 是域，$a\in D$。本章允许多重次调和（psh）函数取 $-\infty$，采用解析圆盘的刻画：函数上半连续，复合任何全纯圆盘后为次调和函数，或恒等于 $-\infty$。也允许整个函数恒为 $-\infty$。这里的一维次调和函数用上半连续与圆周次平均不等式的定义；所有对数都约定 $\log0=-\infty$。

定义多复 Green 函数（约定按自然对数、以 $a$ 为极点）
$$
        g_D(z,a)=\sup\{u(z):u\le0,\ u\text{ 在 }D\text{ 上 psh},
                                  \ u(a)=-\infty,\
                  u(w)\le\log\|w-a\|+C_u\ (0<\|w-a\|<r_u)\},
\tag{82.1}
$$
其中每个候选允许自己的有限常数 $C_u$ 和正半径 $r_u$，小球须包含于 $D$。允许恒 $-\infty$ 使这个族不空；现在定义的是逐点上确界，不先假定它自身上半连续。

两种典型的候选函数是 $\log|F|$ 与 $\log\|z-a\|$（前者 $F$ 全纯，且可以有零点）。例如，对 $\log\|z-a\|$ 用
$$
                  u_\varepsilon(z)=\tfrac12\log(\|z-a\|^2+\varepsilon)
                   \qquad(\varepsilon>0)
$$
逼近，其 Levi 读数对任意向量 $v$ 为
$$
                 \frac{S\|v\|^2-|\langle v,z-a\rangle|^2}{2S^2}\ge0,
                               \qquad S=\|z-a\|^2+\varepsilon .
$$
所以 $u_\varepsilon$ 光滑 psh（其圆盘拉回满足次调和平均不等式），且随 $\varepsilon\downarrow0$ 下降到对数。极限上半连续，圆盘上的次平均不等式可用单调收敛定理保留：在固定紧圆周上各项有共同有限上界，减去此上界后取负再用单调收敛。同一论证对 $\tfrac12\log(|F|^2+\varepsilon)$ 也适用，或者用全纯 $F$ 拉回平面 $\log|z|$ 的同类计算。若拉回恒零，则对数为 $-\infty$，符合定义。

## 82.2　圆盘极点给每一枚解析圆盘一个上界

先在单位圆盘核对，若 $v\le0$ 次调和且 $v(\zeta)\le\log|\zeta|+C$ 在零点附近成立，则
$$
                            v(\zeta)\le\log|\zeta|.
\tag{82.2}
$$
证明可不处理零点的可去性：固定 $0<\epsilon<1$ 和圆半径 $0<R<1$。在穿孔圆盘上 $v-(1-\epsilon)\log|\zeta|$ 次调和，且趋近零参数时其上界为 $\epsilon\log|\zeta|+C\to-\infty$。在外圆 $|\zeta|=R$，其值至多 $-(1-\epsilon)\log R$。利用环域最大值原理，在足够小的内圆和外圆间便有此上界。让内圆趋零、$R\uparrow1$、再让 $\epsilon\downarrow0$，得到 (82.2)。

现在取任一全纯圆盘 $h:\Delta\to D$ 和参数 $h(0)=a,h(t)=z$（$0\le t<1$）。对 (82.1) 中任一 $u$，其圆盘拉回在零参数附近满足 $u(h(\zeta))\le\log|\zeta|+C'$，因为全纯性给 $\|h(\zeta)-a\|\le C''|\zeta|$。若拉回恒为 $-\infty$，估计也成立。由 (82.2) 得 $u(z)\le\log t$。通过圆盘自同构及旋转，这涵盖所有参数的单圆盘。取候选上确界，再对单圆盘参数代价取下确界，得到
$$
                   g_D(z,a)\le\log\tanh\ell_D(a,z).
\tag{82.3}
$$
其中 $\ell_D$ 是[第七十九章](79_extremal_discs_and_intrinsic_metric_topology.md)的单圆盘代价，若无候选则 $\ell_D=+\infty$，右侧为零；若下确界为零，则右侧为 $-\infty$。

## 82.3　全纯试验函数给下界，两个模型达到等号

对任一全纯 $F:D\to\Delta$，可后接圆盘自同构使 $F(a)=0$。若 $F\not\equiv0$，则 $\log|F|$ 满足 (82.1)，因为在极点附近 $F(w)=O(\|w-a\|)$。若 $F\equiv0$，相应下界只是 $-\infty$。因此取全纯试验函数的上确界给
$$
           \log\tanh c_D(a,z)\le g_D(z,a)\le
                                     \log\tanh\ell_D(a,z).
\tag{82.4}
$$
这里关于上、下确界的变换使用 $\log\tanh t$（$t>0$）的单调性与连续性，并分别约定其在零与无穷处的值。

由第七十七章对单位球和多圆盘的显式极值圆盘，知两者都满足 $c=k=\ell$。因此
$$
            g_{\mathbb B^n}(z,a)=\log\|\Phi_a(z)\|_2,\qquad
            g_{\Delta^n}(z,a)=\log\max_j|\phi_{a_j}(z_j)|.
\tag{82.5}
$$
特别在圆盘中，极值就是 $\log|\phi_a(z)|$。另由 (82.1)，若 $D_1\subset D_2$ 为两个域且含极点 $a$，任何 $D_2$ 的候选限制后仍是 $D_1$ 的候选，故 $g_{D_2}(z,a)\le g_{D_1}(z,a)$ 对 $z\in D_1$ 成立。若 $\Phi:D_1\to D_2$ 双全纯，则复合保持 psh，且映射和逆在极点附近局部 Lipschitz，故正反复合均保持对数上界，给出 $g_{D_2}(\Phi(z),\Phi(a))=g_{D_1}(z,a)$。

## 习题

<div data-mb-exercise="ch82-ex01">

**练习 82.1。** 不用高维公式，先在单位圆盘证明 $g_\Delta(z,0)=\log|z|$，再通过圆盘自同构计算任意极点 $a$ 的公式。

</div>

<div data-mb-exercise="ch82-ex02">

**练习 82.2。** 设 $\mathbb B(c,R)$ 为中心 $c$、半径 $R$ 的球，写出极点为球心时的多复 Green 函数；再写出极点为任意 $a\in\mathbb B(c,R)$ 时用单位球公式表达的结果。

</div>

<div data-mb-exercise="ch82-ex03">

**练习 82.3。** 若 $B(a,r)\subset D\subset B(a,R)$ 且 $0<r<R<\infty$，对 $z\in B(a,r)\setminus\{a\}$ 用域包含和第 82.2 题求 $g_D(z,a)$ 的两个对数界。

</div>

<div data-mb-exercise="ch82-ex04">

**练习 82.4。** 在极点为 $a=(1/3,0)$ 的双圆盘中，计算 $z=(0,1/2)$ 处的多复 Green 函数，并找出一枚直接达到下界的试验函数。

</div>

<div data-mb-exercise="ch82-ex05">

**练习 82.5。** 证明 $(82.1)$ 在 $D=\mathbb C^n$ 上给恒 $-\infty$ 的函数。通过沿两点确定的复直线构造任意大半径的圆盘，再用 (82.2)。

</div>

[本章习题解答](SOLUTIONS.md#第八十二章)
