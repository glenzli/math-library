# 第五十六章　相对 Brauer 群与二阶 Galois 上同调：交叉积的张量积与完整分类

一般有限 Galois 群上的交叉积已经有了严谨构造和分裂判据：一个上循环给一个中心单代数，一个上边界给一个分裂代数。但是要得到相对 Brauer 群的完整分类，还要解决两个问题。其一，两个交叉积相张后是否对应上循环的逐点乘积；其二，任意被该 Galois 扩张分裂的中心单代数是否都能在 Brauer 群中由这种交叉积表示。我们将在非交换 Galois 群中重新核对对角幂等元的置换规则，再用半线性矩阵的射影乘法产生真正的二阶上循环。于是上章定义的二阶 Galois 上同调不再只是形式代数对象，而与相对 Brauer 群给出实际的一一对应。

## 56.1 非交换 Galois 群中的张量矩阵角

固定 $L/k$ 为有限 Galois 扩张，$G=\operatorname{Gal}(L/k)$，$n=|G|$。设 $\alpha,\beta$ 为两个[归一化二阶上循环](55_galois_crossed_products_and_coboundary_splitting.md)，对应交叉积记为 $C(\alpha),C(\beta)$，其中实施基分别为 $u_g,v_g$。令
$$
 B=C(\alpha)\otimes_k C(\beta),\qquad D=L\otimes_k L\subset B .
$$
选择 $L/k$ 的本原元，并在 $L$ 上把它的不可约多项式分解为互异线性因子，和[循环情形的张量分解](52_cyclic_algebra_tensor_corners_and_brauer_multiplication.md)一样得到
$$
 D\simeq\prod_{t\in G}L,\qquad
 \pi_t(x\otimes y)=x\,t(y).
$$
令 $e_t$ 为第 $t$ 个坐标上的单位幂等元，令 $e=e_1$。定义 $w_g=u_g\otimes1,\ z_g=u_g\otimes v_g$。共轭 $w_g$ 在 $D$ 上作用为 $g\otimes\operatorname{id}$，共轭 $z_g$ 作用为 $g\otimes g$。特别地，对简单张量 $d$ 直接计算有
$$
 \begin{aligned}
 \pi_t((g\otimes\operatorname{id})(d))&=g(\pi_{g^{-1}t}(d)),\\
 \pi_t((g\otimes g)(d))&=g(\pi_{g^{-1}tg}(d)).
 \end{aligned}
$$
这两个式子延伸到所有 $d\in D$。故
$$
 w_g e_t w_g^{-1}=e_{gt},
 \qquad z_g e_t z_g^{-1}=e_{gtg^{-1}}.
$$
第二式在非交换群中通常会移动下标 $t$，因此不能照搬交换群中「保持所有幂等元」的结论。不过它仍然保持单位下标上的 $e=e_1$，这正是构造矩阵角所需要的。

定义 $E_{gh}=w_g e w_h^{-1}$。如果 $h=k$，则
$E_{gh}E_{kl}=w_g e^2 w_l^{-1}=E_{gl}$；若 $h\ne k$，因 $w_h^{-1}w_k$ 的共轭作用在 $D$ 上对应 $h^{-1}k\otimes\operatorname{id}$，它把 $e$ 送到 $e_{h^{-1}k}$，与 $e$ 正交，故 $e w_h^{-1}w_ke=0$。因此
$$
 E_{gh}E_{kl}=\delta_{h,k}E_{gl},\qquad
 \sum_g E_{gg}=\sum_g e_g=1.
$$
这些是完整的 $n$ 阶矩阵单位。利用上一章循环情形已经具体构造过的矩阵角同构，
$$
 B\simeq M_n(eBe).
$$
这一同构可写为 $x\mapsto (E_{1g}xE_{h1})_{g,h}$；其逆映射为条目矩阵 $(x_{gh})\mapsto\sum_{g,h}E_{g1}x_{gh}E_{1h}$。验证只用矩阵单位恒等式，不要求 $w_g$ 自己构成普通的群表示。由于 $\dim_k B=n^4$，得 $\dim_k eBe=n^2$。

## 56.2 角代数恰实现上循环相乘

在角代数 $eBe$ 中通过 $l\mapsto e(l\otimes1)$ 识别 $L$，这由 $\pi_1$ 是乘法映射保证。设 $U_g=e z_g=z_g e$，为角中的可逆元，实施 $g$ 在该子域上的作用。它们的乘法为
$$
 \begin{aligned}
 U_g U_h &=e z_g z_h
 =e(\alpha(g,h)\otimes\beta(g,h))z_{gh}\\
 &=e(\alpha(g,h)\beta(g,h)\otimes1)U_{gh}.
 \end{aligned}
$$
末步使用 $eD$ 的对角坐标 $\pi_1(x\otimes y)=xy$，所以在角代数中两份扩张域的这些系数相乘。于是 $U_g$ 满足交叉积 $C(\alpha\beta)$ 的定义关系，其中 $(\alpha\beta)(g,h)=\alpha(g,h)\beta(g,h)$。把 $l u_g$ 送到 $e(l\otimes1)U_g$，给非零保单位代数同态
$$
 C(\alpha\beta)\longrightarrow eBe.
$$
源单（上章已经证明），故单射；两端均为 $n^2$ 维，所以是同构。结合矩阵单位，得到实际同构
$$
 \boxed{C(\alpha)\otimes_k C(\beta)\simeq M_n(C(\alpha\beta)).}
$$
因此上循环乘法与 Brauer 群乘法相符。更换上循环的上边界代表只改变实施元的缩放，不改变代数同构类；由分裂判据，$[C(\alpha)]=[k]$ 恰当且仅当 $\alpha$ 为上边界。故
$$
 H^2(G,L^\times)\longrightarrow\operatorname{Br}(L/k),
 \qquad [\alpha]\longmapsto[C(\alpha)]
$$
为单射群同态。此处左边 $[\alpha]$ 指上同调类，右边 $[C(\alpha)]$ 指 Brauer 类；二者乘法已通过实际矩阵角同构相连。

## 56.3 从分裂矩阵的射影半线性作用取得满射

设 $A$ 为任意被 $L$ 分裂的中心单 $k$ 代数，次数为 $m$。选一个 $L$ 代数同构
$$
 \iota:A\otimes_k L\simeq M_m(L).
$$
将 $G$ 的自然半线性作用运输到右边，得到一族 $\Phi_g$，满足 $\Phi_g\Phi_h=\Phi_{gh}$。其共同固定代数就是 $\iota(A\otimes1)$（按 $k$ 基展开系数，与[循环相对 Brauer 群证明](53_relative_brauer_group_for_cyclic_extensions.md)相同）。和循环情形一样，$\Phi_g$ 与逐项 $g^{-1}$ 的复合是 $L$ 线性矩阵自同构，由 Skolem–Noether 可取 $P_g\in\operatorname{GL}_m(L)$ 使
$$
 \Phi_g(X)=P_g\,g(X)\,P_g^{-1}.
$$
可以要求 $P_1=I_m$。在 $V=L^m$ 上定义 $U_g=P_g g$，即 $U_g$ 是 $g$ 半线性可逆算子，以共轭实施 $\Phi_g$。因 $\Phi_g\Phi_h=\Phi_{gh}$，$U_gU_h$ 与 $U_{gh}$ 对矩阵代数的共轭相同；二者都为 $gh$ 半线性，故 $U_gU_h U_{gh}^{-1}$ 是与所有矩阵交换的 $L$ 线性算子，只能是非零标量。因此存在 $\alpha(g,h)\in L^\times$ 使
$$
 U_gU_h=\alpha(g,h)U_{gh},\qquad
 \alpha(g,h)I_m=P_g\,g(P_h)\,P_{gh}^{-1}.
$$
由 $U_1=I$ 知 $\alpha$ 归一化。比较三个算子复合的两种括号，左侧给 $\alpha(g,h)\alpha(gh,t)U_{ght}$，右侧因 $U_g$ 半线性给 $g(\alpha(h,t))\alpha(g,ht)U_{ght}$。由可逆性消去 $U_{ght}$，正得到二阶上循环方程。这样我们真正从分裂数据产生了一组 $L^\times$ 系数，而没有假定 Galois 群交换。

因为 $U_g l=g(l)U_g$ 且上述乘积关系成立，所以 $V$ 是交叉积 $C(\alpha)$ 的 $k$ 线性模。另一方面 $A$ 在 $V$ 中以其 $L$ 线性分裂矩阵作用，故与 $L$ 标量交换；它又与全部 $U_g$ 交换，因为它正好是全部 $\Phi_g$ 的固定代数。于是有保单位代数同态
$$
 A\otimes_k C(\alpha)\longrightarrow\operatorname{End}_k(V),
 \qquad X\otimes Y\longmapsto XY.
$$
源为中心单代数（中心单代数张量积定理），所以这个非零同态单射；源靶维数同为 $m^2n^2$，因而同构。因此 $[A][C(\alpha)]=[k]$，即 $[A]=[C(\alpha^{-1})]$，其中 $\alpha^{-1}$ 为逐点逆上循环。原 Brauer 类确实在单射群同态的像中，所以该同态也是满射。

我们得到完整的分类定理
$$
 \boxed{\operatorname{Br}(L/k)\simeq H^2(G,L^\times).}
$$
这里使用的是普通有限 Galois 扩张；不同的扩张需要分别使用其 Galois 群与作为系数的扩张域乘法群。循环情形用[上循环进位化简](55_galois_crossed_products_and_coboundary_splitting.md)把右边识别为 $k^\times/N(L^\times)$，正好恢复前两章的循环相对 Brauer 群分类。

最后说明上循环的选择依赖：若把每个 $P_g$ 改为 $b_gP_g$，其中 $b_g\in L^\times,b_1=1$，则新上循环为 $\alpha\delta b$，所以其上同调类不变。若改变分裂矩阵坐标为 $X\mapsto QXQ^{-1}$，则新实施算子为 $QU_gQ^{-1}$，两个这样的算子相乘所差的标量仍为原来的 $\alpha(g,h)$，因为 $Q$ 为 $L$ 线性。若再另选实施矩阵，仍只是相差 $L^\times$ 标量。因此该分类与这些辅助选择无关，且按本节实施约定，从 $A$ 的分裂数据获得的是逆 Brauer 类的上循环。

## 习题

<div data-mb-exercise="ch56-ex01">

在非交换 $G$ 中，直接从 $\pi_t(x\otimes y)=x t(y)$ 推导 $\pi_t((g\otimes g)d)=g(\pi_{g^{-1}tg}(d))$。说明为何单位坐标对应的幂等元仍然不变。

</div>

<div data-mb-exercise="ch56-ex02">

用矩阵单位公式验证在一般 Galois 扩张情形 $E_{gh}E_{kl}=\delta_{h,k}E_{gl}$，并解释它不要求 $w_gw_h=w_{gh}$。

</div>

<div data-mb-exercise="ch56-ex03">

若两个归一化二阶上循环 $\alpha,\beta$ 对应的交叉积 Brauer 等价，证明 $\alpha\beta^{-1}$ 为一个二阶上边界；进而说明这两个交叉积其实为同构的 $k$ 代数。

</div>

<div data-mb-exercise="ch56-ex04">

从射影半线性实施矩阵 $P_g$ 的等式 $P_g g(P_h)=\alpha(g,h)P_{gh}$ 取行列式，证明 $\alpha^m$ 是一个上边界，其中 $m$ 为原中心单代数的次数。由此说明原 Brauer 类的阶整除 $m$。

</div>

<div data-mb-exercise="ch56-ex05">

对有限 Galois 群 $G$ 的任意归一化二阶上循环 $\alpha$，置 $b_g=\prod_{t\in G}\alpha(g,t)$。对上循环方程中的 $t$ 遍历全群求乘积，证明 $\alpha^{|G|}=\delta b$。结合前一题，若中心单代数次数与某个有限 Galois 分裂域次数互素，可以得出什么结论？

</div>
