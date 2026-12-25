# 第一百二十四章　正线丛与有限阶截面插值

上一章表明，一个线性系是否给出射影嵌入，可以归结为全纯截面能否分离点和一阶方向。本章从正曲率线丛出发证明一个更强的局部结论：固定有限个点、固定每一点的有限阶 Taylor 数据，当张量幂足够高时，可以用全局全纯截面同时实现这些数据。困难不在局部写出多项式，而在于怎样校正拼接引入的非全纯部分，又不破坏规定的 Taylor 系数。

## 124.1　问题的准确形式

设 $X$ 是紧复流形，复维 $n\ge1$；$L$ 是带光滑 Hermitian 度量的全纯线丛，曲率形式 $\omega=iF_L$ 严格正。因为它局部写作 $i\partial\bar\partial\phi$，故全局闭，$X$ 是紧 Kähler 流形。

固定互异点 $p_1,\ldots,p_s$ 和正整数 $r_1,\ldots,r_s$。在每个点取中心为零的全纯坐标及全纯局部框架 $e_j$。给定一组多项式 $P_j(z)$，各项总次数小于 $r_j$。我们要找全局全纯截面 $\sigma\in H^0(X,L^{\otimes m})$，使它在 $p_j$ 邻域有
$$
                 \sigma=(P_j(z)+O(|z|^{r_j}))e_j^{\otimes m}.
\tag{124.1}
$$
全纯余项的这一阶估计等价于总次数小于 $r_j$ 的 Taylor 系数全部为零，因此目标可表述为向 $\bigoplus_j (L^{\otimes m})_{p_j}/\mathfrak m_{p_j}^{r_j}(L^{\otimes m})_{p_j}$ 的截面取芽映射满射，此处下标 $p_j$ 表示全纯截面芽模，不是单独的线丛纤维。

当 $n\ge2$ 时，在所有 $p_j$ 处爆破得到 $\pi:Y\to X$，各例外除子为 $E_j$。在第七十章的坐标 $z_i=t,z_k=tw_k$ 中，$\pi^*f$ 被 $t^r$ 整除当且仅当全纯芽 $f$ 的消失阶至少为 $r$（要求在整个例外除子邻域成立）。一方面每个次数至少 $r$ 的单项式确实含 $t^r$；另一方面若最低非零齐次项 $H_d$ 次数 $d<r$，存在方向 $[u]$ 使 $H_d(u)\ne0$，沿此方向拉回的首项为非零常数乘 $t^d$，不可能被 $t^r$ 整除。因而 Taylor 约束转变为沿各 $E_j$ 的除子消失阶。

## 124.2　固定除子惩罚后的高幂正性

对固定的正整数 $a_j$，考虑线丛
$$
 B_m=\pi^*(L^{\otimes m}\otimes K_X^{-1})
                      \otimes\mathcal O_Y(-\sum_j a_j E_j).
\tag{124.2}
$$
断言当 $m$ 充分大时 $B_m$ 具有正曲率度量。证明所需的几何输入可从第七十至七十二章的爆破模型读出：$\mathcal O_Y(-E_j)|_{E_j}\simeq\mathcal O_{\mathbb P^{n-1}}(1)$；取这个线丛的一个全局光滑 Hermitian 度量，并在 $E_j$ 的邻域修改，使限制于 $E_j$ 的度量为标准 Fubini–Study 线丛度量。修改的办法是取期望度量与原度量之比的对数（沿 $E_j$ 的光滑实函数），将它延拓到管状邻域并乘截断函数。因 $E_j$ 互不相交，还可以使其它 $\mathcal O(-E_k)$ 的度量在 $E_j$ 邻域为平坦：当 $k\ne j$ 时，除子 $E_k$ 的标准截面在此邻域无零，从而局部平凡化 $\mathcal O(-E_k)$。

令 $C$ 表示 $\pi^*K_X^{-1}\otimes\mathcal O(-\sum_j a_j E_j)$ 所取度量的实曲率形式，则 $iF_{B_m}=m\pi^*\omega+C$。在每个例外除子上，$\ker d\pi$ 是该除子的切空间，$C$ 在其中严格正，而离开所有例外除子时 $\pi$ 为局部双全纯，$\pi^*\omega$ 严格正。为得到统一的 $m$，在紧流形 $Y$ 任选光滑背景 Hermitian 度量，在其单位切向量丛考虑函数 $A(v)=\pi^*\omega(v)$ 与 $c(v)=C(v)$（实 $(1,1)$ 形式的 Hermitian 二次型）。前者非负，且在 $A=0$ 上后者为正。紧性保证存在 $\delta>0$，使 $A\le\delta$ 时 $c>0$；否则可取 $A\to0,c\le0$ 的单位向量列并取极限而矛盾。又 $c$ 有下界 $-M$，故在 $A>\delta$ 时只要 $m\delta>M$ 就有 $mA+c>0$。如果 $A=0$ 的集合为空，则 $A$ 本身有正下界，结论仍成立。证毕。

同一证明也适用于 $\pi^*L^{\otimes m}\otimes\mathcal O(-\sum_j E_j)$，因而其正曲率直接给出 $Y$ 的 Kähler 性。若 $n=1$，无需爆破：取 $Y=X$、$\pi=\operatorname{id}$、$E_j=p_j$ 为点除子；这时证明只用 $\omega$ 严格正及固定光滑曲率有界。

## 124.3　由 Kodaira 消失解带零点条件的方程

记 $D=\sum_j r_jE_j$，$M_m=\pi^*L^{\otimes m}\otimes\mathcal O_Y(-D)$。由第七十一章的典范丛公式
$$
                  K_Y=\pi^*K_X\otimes
                         \mathcal O_Y((n-1)\sum_j E_j),
$$
得到
$$
       M_m=K_Y\otimes
       \left[\pi^*(L^{\otimes m}\otimes K_X^{-1})
                    \otimes\mathcal O_Y(-\sum_j(r_j+n-1)E_j)\right].
\tag{124.3}
$$
括号中的线丛正是 (124.2)，其中各 $a_j=r_j+n-1>0$。因此对充分大的 $m$，在紧 Kähler 流形 $Y$ 上应用第一百一十八章的 Kodaira 消失（结合 Dolbeault 同构），有
$$
                         H^{0,1}_{\bar\partial}(Y,M_m)=0.
\tag{124.4}
$$

在 $X$ 上先用截断函数构造光滑截面 $\widetilde\sigma=\sum_j\chi_j P_j e_j^{\otimes m}$，其中各 $\chi_j$ 支持于互不相交的坐标邻域，在 $p_j$ 附近等于 $1$。拉回到 $Y$ 后，$\bar\partial(\pi^*\widetilde\sigma)$ 在每个 $E_j$ 的邻域恒为零。记 $\tau_D$ 为 $\mathcal O(D)$ 的标准全纯截面（零除子恰为 $D$），则
$$
                   g=\frac{\bar\partial(\pi^*\widetilde\sigma)}{\tau_D}
$$
在除子外定义，并在除子邻域直接延拓为零，是全局光滑 $M_m$ 值 $(0,1)$ 形式。由于 $\tau_D$ 全纯，$\bar\partial_{M_m}g=0$ 在除子外成立，再由光滑性处处成立。由 (124.4)，存在光滑 $u$ 满足 $\bar\partial_{M_m}u=g$。于是
$$
                         S=\pi^*\widetilde\sigma-\tau_Du
\tag{124.5}
$$
是全纯 $\pi^*L^{\otimes m}$ 截面。注意 $u$ 在各 $E_j$ 的邻域是全纯的，因为 $g=0$；故修正项在那里全纯且沿 $E_j$ 被其局部方程的 $r_j$ 次幂整除。

## 124.4　下降与 Taylor 值的保持

当 $n\ge2$，截面 $S$ 在 $Y\setminus\bigcup E_j$ 对应 $X\setminus\{p_1,\ldots,p_s\}$ 上全纯截面。在 $p_j$ 邻域的全纯框架中，该截面为全纯函数；由多复变 Hartogs 孤立点延拓（第十一章），它唯一延拓过 $p_j$。所得全局全纯截面记为 $\sigma$，其拉回等于 $S$，因为二者在稠密开集相等。

在 $E_j$ 附近，(124.5) 给 $\pi^*(\sigma-P_j e_j^{\otimes m})=-\tau_Du$。由第 124.1 节的齐次项测试，原截面差在 $p_j$ 的消失阶至少为 $r_j$。当 $n=1$ 时下降是恒等，$\tau_D$ 本身在 $p_j$ 具有相应零阶，结论也成立。这证明 (124.1) 对任意 Taylor 数据成立。更准确地说，对固定点集和固定阶数存在 $m_0$，使所有整数 $m\ge m_0$ 均可插值，而 $m_0$ 不依赖给出的 $P_j$，因为正性与消失估计的选择并未用到这些多项式。

注意本证明没有得到对任意移动点集一致的 $m_0$：爆破的位置和构造的曲率度量均依赖固定点集。下一章将用紧性与乘幂解决射影嵌入所需的一致性，而不直接假定上述估计在点相互趋近时保持一致。

## 习题

<div data-mb-exercise="ch124-ex01">

**练习 124.1。** 在 $\mathbb C^2$ 中给定 $f(x,y)=x^2-xy+y^3$。在爆破的 $x=t,y=tw$ 图中计算拉回，并证明沿整个例外曲线的消失阶恰为 $2$。

</div>

<div data-mb-exercise="ch124-ex02">

**练习 124.2。** 若实连续函数 $A,c$ 定义于紧空间，满足 $A\ge0$ 且 $A=0$ 时 $c>0$，给出整数 $m_0$ 存在的完整证明，使 $mA+c>0$ 对每个 $m\ge m_0$ 恒成立。

</div>

<div data-mb-exercise="ch124-ex03">

**练习 124.3。** 设 $n=3$，在两个点爆破，要求一个点保留一次项，另一点保留二次项。写出 (124.3) 中正线丛两例外除子的系数。

</div>

<div data-mb-exercise="ch124-ex04">

**练习 124.4。** 解释 (124.5) 中 $u$ 不必全局全纯而仍能得到全纯截面 $S$，并说明为什么恰好在除子附近能够要求 $u$ 全纯。

</div>

<div data-mb-exercise="ch124-ex05">

**练习 124.5。** 对 $\mathbb P^1$ 上的 $\mathcal O(m)$，选两个互异仿射点 $z=0,1$，分别规定 Taylor 系数到一次、二次项。用多项式插值给出这一情形的最小可保证插值的 $m$。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十四章)
