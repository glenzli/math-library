# 第一百三十五章　Tian–Todorov 括号恒等式与形式无障碍

上一章的递推表明，即使一阶方向已知，二次括号仍可能逐阶产生障碍。然而当紧 Kähler 流形的典范丛全纯平凡时，一个处处非零的全纯顶次形式会将切丛值括号变成普通微分形式的恰当性问题。配合 Kähler 的 $dd^c$ 引理，可以在所有阶上消除障碍。本章给出这一形式无障碍结论的完整论证，明确区别于还需解析收敛步骤的 Bogomolov–Tian–Todorov 定理。

## 135.1　全纯体积形式与收缩

设 $X$ 复维 $n\ge2$，且有处处非零的全纯顶次形式 $\Omega$。定义
$$
            I_\Omega:\mathcal A^{0,p}(X,T^{1,0}X)
                       \longrightarrow\mathcal A^{n-1,p}(X),
               \quad I_\Omega(a)=\sum_I d\bar z_I\wedge\iota_{a_I}\Omega ,
\tag{135.1}
$$
其中 $a=\sum d\bar z_I\otimes a_I$。这里约定反全纯楔积块在前，避免后续 $\bar\partial$ 的额外符号。因为对非零顶次形式收缩给 $T^{1,0}_x$ 到 $(n-1,0)$ 形式空间的线性同构，(135.1) 逐点为同构，并且全局定义。$\Omega$ 全纯，故在全纯坐标中直接求反全纯微分得到
$$
                              \bar\partial I_\Omega=I_\Omega\bar\partial.
$$
这把切丛值 Dolbeault 上同调同构到普通 Dolbeault 上同调 $H^{n-1,p}_{\bar\partial}(X)$。

称一个切丛值形式 $a$ 满足体积形式规范，若 $\partial I_\Omega(a)=0$。对局部 $(1,0)$ 向量场 $u=\sum_j u^j\partial_{z_j}$，写 $\Omega=h(z)\,dz_1\wedge\cdots\wedge dz_n$，$h$ 为无零全纯函数。直接展开收缩：
$$
              \iota_u\Omega=\sum_j(-1)^{j-1}u^jh\,
                         dz_1\wedge\cdots\widehat{dz_j}\cdots\wedge dz_n .
$$
取 $\partial$ 时只有对第 $j$ 个系数作 $\partial_{z_j}$ 导数的项存活，故
$$
                    \partial\iota_u\Omega=
                         \left(\frac{1}{h}\sum_j\partial_{z_j}(hu^j)\right)\Omega.
\tag{135.2}
$$
括号内可视为相对于 $\Omega$ 的全纯方向散度，向量场本身不要求全纯。一般 $p$ 次形式的规范 $\partial I_\Omega(a)=0$ 等价于每个分量向量场的 (135.2) 为零：取 $\partial$ 穿过反全纯形式的符号为 $(-1)^p$，不同指标组相互独立，所以零条件逐项成立。

## 135.2　散度为零的括号变成恰当形式

对两个光滑 $(1,0)$ 场 $u,v$，定义仅使用全纯方向微分的 Cartan 算子
$$
                         \mathcal L_u^\partial
                                        =\partial\iota_u+\iota_u\partial
$$
作用于 $(k,0)$ 形式。它满足
$$
                   [\mathcal L_u^\partial,\iota_v]=\iota_{[u,v]} .
\tag{135.3}
$$
可在坐标中验证：两个算子的交换子对楔积具有收缩算子的分次乘积法则，在标量函数上为零；在 $dz_a$ 上，$\mathcal L_u^\partial\iota_v dz_a=u(v^a)$，$\iota_v\mathcal L_u^\partial dz_a=v(u^a)$，差为 $[u,v]^a$。因普通 $(k,0)$ 形式由函数与一形式楔积生成，恒等式在全复形上成立。

若 $\partial\iota_u\Omega=\partial\iota_v\Omega=0$，并注意 $\partial\Omega=0$（已是顶次），则 $\mathcal L_u^\partial\Omega=0$。由 (135.3) 得
$$
 \iota_{[u,v]}\Omega
  =\mathcal L_u^\partial\iota_v\Omega-\iota_v\mathcal L_u^\partial\Omega
  =\partial\iota_u\iota_v\Omega .
\tag{135.4}
$$

现在设 $a,b$ 均为 $T^{1,0}X$ 值 $(0,1)$ 形式，满足体积形式规范。写局部系数为 $a_j,b_k$。由 (135.2)，每个这样的系数向量场均满足散度条件，所以 (135.4) 给
$$
             I_\Omega([a,b])=\partial P(a,b),\qquad
             P(a,b)=\sum_{j,k}d\bar z_j\wedge d\bar z_k
                                      \wedge\iota_{a_j}\iota_{b_k}\Omega .
\tag{135.5}
$$
$\partial$ 穿过两个反全纯形式不产生负号，故公式与 (135.1) 的规范一致。$P(a,b)$ 是全局 $(n-2,2)$ 形式，由双线性张量收缩及楔积给出，不依赖局部坐标选择。式 (135.5) 是本章的 Tian–Todorov 型括号恒等式：两个满足体积形式规范的切丛值一次形式的括号，经 $I_\Omega$ 变成普通形式的 $\partial$ 恰当项。不需要这两个一次形式本身分别 $\bar\partial$ 闭。

## 135.3　用 Kähler 引理消去所有形式障碍

**定理 135.1（形式无障碍）。** 若 $X$ 是紧 Kähler 流形且典范丛全纯平凡，则 $H^{0,1}(X,T^{1,0}X)$ 中的任一类都能延拓为 Maurer–Cartan 方程的单参数形式幂级数解。并且可令所有系数满足体积形式规范。

**证明。** 对复维一，二次形式空间为零，结论由前章直接得到（规范也可取普通调和代表的逆像）；复维零则没有非零一阶方向。现假设 $n\ge2$。令 $\Omega$ 为一个全纯非零典范框架，使用 (135.1) 的 Dolbeault 同构将给定一阶类映为 $H^{n-1,1}(X)$ 中的类。由 Kähler Hodge 分解，取其调和代表 $\eta_1$；Kähler 恒等式使 $\eta_1$ 同时满足 $\bar\partial\eta_1=\partial\eta_1=0$。故 $\mu_1=I_\Omega^{-1}\eta_1$ 给出原类的闭代表并满足规范。

假设已选择 $\mu_j$ 对 $j<m$ 满足规范及低阶 Maurer–Cartan 条件。令 $Q_m$ 为前章 (134.6) 的右端，依 (134.5) 有 $\bar\partial Q_m=0$。又由 (135.5)，$I_\Omega([\mu_i,\mu_j])$ 逐项为 $\partial$ 恰当，故
$$
              I_\Omega(Q_m)\in\operatorname{im}\partial
                                             \cap\ker\bar\partial.
$$
它亦 $\partial$ 闭（$\partial^2=0$），且是纯 $(n-1,2)$ 型形式。由紧 Kähler 流形的 $dd^c$ 引理（第六十八章），存在全局光滑 $(n-2,1)$ 形式 $\eta_m$ 使
$$
                            I_\Omega(Q_m)=\partial\bar\partial\eta_m.
$$
定义 $\mu_m$ 为满足 $I_\Omega(\mu_m)=\partial\eta_m$ 的唯一切丛值 $(0,1)$ 形式。它满足 $\partial I_\Omega(\mu_m)=0$；又
$$
   I_\Omega(\bar\partial\mu_m)=
             \bar\partial\partial\eta_m=-\partial\bar\partial\eta_m
                                     =-I_\Omega(Q_m).
$$
由收缩同构单射得 $\bar\partial\mu_m=-Q_m$，正是延拓方程。这一步对所有 $m\ge2$ 都能重复，故得到满足全部阶数的形式解，并每阶保留规范。证毕。

## 135.4　形式无障碍和完整解析结论的差距

这一证明的核心不是 $H^{0,2}(X,T^{1,0}X)$ 消失，而是相关二次括号经过收缩后落在普通 $\partial$ 像中，继而由 $dd^c$ 引理在原 Dolbeault 复形中也成为正合项。这比假设整个障碍空间为零弱得多。复环面的情形已经给出障碍空间非零、实际无障碍的具体例子。

本章只证明形式幂级数意义下的一阶方向均可延拓。完整的 Bogomolov–Tian–Todorov 无障碍定理（这里取紧 Kähler 且典范丛全纯平凡的情形）进一步给局部复结构变形的光滑解析参数空间。由本章推导走到这一解析结论，仍须选择适当的椭圆规范、证明解的收敛和局部变形空间的正确参数化，或调用完整的解析变形理论；本章不将形式归纳冒充这一收敛证明。现有推导已明确解释为什么典范丛平凡与 Kähler 条件成为关键假设：前者提供全局收缩同构，后者将普通 $\partial$ 恰当项变成可以保持规范的 $\partial\bar\partial$ 像。

## 习题

<div data-mb-exercise="ch135-ex01">

**练习 135.1。** 在 $\mathbb C^2$ 上取 $\Omega=dz_1\wedge dz_2$、$u=z_1\partial_{z_1}-z_2\partial_{z_2}$、$v=\partial_{z_1}$。计算两场相对 $\Omega$ 的散度，并直接核对 (135.4)。

</div>

<div data-mb-exercise="ch135-ex02">

**练习 135.2。** 设 $\Omega=e^{z_1}dz_1\wedge dz_2$。求 $u=\partial_{z_1}$ 与 $v=e^{-z_1}\partial_{z_1}$ 的散度，说明体积形式改变为何可能改变散度为零的条件。

</div>

<div data-mb-exercise="ch135-ex03">

**练习 135.3。** 给定 $\partial$、$\bar\partial$ 闭且 $\partial$ 恰当的 $(n-1,2)$ 型形式 $F$ 于紧 Kähler 流形，证明存在 $(n-1,1)$ 型形式 $\zeta$ 同时满足 $\bar\partial\zeta=-F$ 与 $\partial\zeta=0$。

</div>

<div data-mb-exercise="ch135-ex04">

**练习 135.4。** 设 $X$ 为复维 $3$ 的紧 Kähler 流形，典范丛全纯平凡。说明各个形式空间 $I_\Omega(\mu_m),I_\Omega(Q_m),P(\mu_i,\mu_j),\eta_m$ 的型别，并用型别核对第 135.3 节两个求导公式。

</div>

<div data-mb-exercise="ch135-ex05">

**练习 135.5。** 在复维 $3$ 的复环面上，给定任意一阶类 $\alpha$，使用常系数代表和标准体积形式证明可直接令 $\mu(t)=t\alpha$，而不需要高次校正；指出这一具体例子中为何还得到实际变形而不只是形式解。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十五章)
