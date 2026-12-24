# 第三十四章　点质量是搬过去，还是留在原地

[第十九章](19_flat_norm_and_current_smoothing.md)发现，一正一负两个单位点质量的平坦距离是距离与二者总质量中的较小值。多个点就不能对每一对分别算完再相加，因为一个点的质量不能同时发给所有邻点。本章把这种竞争写成有限线性规划：可搬的质量付线段长度，没配上的质量按两头剩余各自计价；最优值和允许任意正规流填充的定义完全相同。

## 34.1 搬运计划给出一个流分解

令 $\lambda>0$，对紧支零维正规流 $T$ 定义带尺度的平坦范数
$$
\mathcal F_\lambda(T)
=\inf_{T=R+\partial S}\bigl(\mathbf M(R)+\lambda\mathbf M(S)\bigr).
\tag{34.1}
$$
这里仍允许系数为实数的紧支正规流，$R$、$S$ 次数分别为零、一；不限制填充必须落在初始点集上。$\lambda=1$ 正是第十九章的定义。视有限带符号测度为零维流，$[x]$ 表示在点 $x$ 取值的单位点质量。

令
$$
T=\sum_{i=1}^p a_i[x_i]-\sum_{j=1}^q b_j[y_j],\quad
A=\sum_i a_i,\quad B=\sum_j b_j ,
\qquad a_i,b_j\ge0.
$$
两份正点质量列表可有重合位置；不要求一开始已经做了 Jordan 分解。一个**部分配对**是非负数表 $z_{ij}$，各行和不超过 $a_i$，各列和不超过 $b_j$。定义它的代价
$$
C_\lambda(z)
=A+B-2\sum_{i,j}z_{ij}
+\lambda\sum_{i,j}|x_i-y_j|\,z_{ij}.
\tag{34.2}
$$
第一部分是两个列表里尚未用掉的总质量，后面是已配对质量的搬运费。

**命题 34.1（配对给出的上界）。** 有 $\mathcal F_\lambda(T)\le C_\lambda(z)$ 对每个部分配对成立。

**证明。** 将从 $y_j$ 到 $x_i$ 的有向线段所定义的一维流乘 $z_{ij}$，把这些流相加为 $S$；若两点重合则这条线段流为零。它的边界为 $\sum_{ij}z_{ij}([x_i]-[y_j])$，质量至多 $\sum_{ij}|x_i-y_j|\,z_{ij}$，因为线段可能重叠而抵消。从 $T$ 中减去这个边界，余下的流 $R$ 只由两份未配质量组成，质量至多为 $A+B-2\sum z_{ij}$。这些都是紧支正规流，代入定义便证明上界。定向不能写反，否则配对的正负点会在边界上被加倍，而不是被消去。

## 34.2 反过来，给出与最优搬运同价的测试函数

**定理 34.2（原子部分输运公式）。** 对上述原子流，
$$
\mathcal F_\lambda(T)
=\min_z C_\lambda(z)
=\sup_{\substack{|\varphi|\le1\\\operatorname{Lip}(\varphi)\le\lambda}}
\left(\sum_i a_i\varphi(x_i)-\sum_j b_j\varphi(y_j)\right).
\tag{34.3}
$$
这里右边可取定义在整个 $\mathbb R^d$ 的 Lipschitz 函数；配对最小值和测试函数最大值均可达到。

**证明。** 首先对光滑紧支 $\varphi$，由任意分解及质量界，
$$
T(\varphi)=R(\varphi)+S(d\varphi)
\le\mathbf M(R)+\lambda\mathbf M(S)
$$
只要 $|\varphi|\le1$ 且 $|d\varphi|\le\lambda$。同样的下界对一般有界 Lipschitz 函数成立：用非负单位卷积核平滑，保住上界 $1$ 与 Lipschitz 常数，再乘大球截断，使其在 $\operatorname{supp}T$ 的固定邻域为一，且梯度额外只增 $O(L^{-1})$，其中 $L$ 是截断半径；适当乘趋向一的常数即可把梯度界压回 $\lambda$。先放大 $L$ 再缩小卷积尺度，就在 $T$ 的支集上一致收敛，得到 $\sup T(\varphi)\le\mathcal F_\lambda(T)$。这一点也对任何紧支零维测度成立。

只剩推出和 $\min C_\lambda$ 一样好的测试函数。记 $d_{ij}=|x_i-y_j|$。最小化 (34.2) 等价于在有限配对多面体上最大化节省 $\sum_{ij}(2-\lambda d_{ij})z_{ij}$。由有限维线性规划强对偶，其最大值等于
$$
\min_{u_i,v_j\ge0}
\left\{\sum_i a_i u_i+\sum_j b_j v_j:\quad
u_i+v_j\ge2-\lambda d_{ij}\right\}.
\tag{34.4}
$$
配对可行集非空且有界，故最优值有限，线性规划的定理给出可达到的对偶值。取一组最优 $u,v$，令
$$
\varphi(z)=
\min\!\left(1,\ \max\!\left(-1,\ \max_i\{1-u_i-\lambda|x_i-z|\}\right)\right).
\tag{34.5}
$$
每个被取最大值的函数的 Lipschitz 常数不超过 $\lambda$，取有限最大值和截断仍保持此界。因 $u_i\ge0$，在 $x_i$ 上有 $\varphi(x_i)\ge1-u_i$；由对偶约束，未截断的最大值在 $y_j$ 上至多为 $v_j-1$，且 $v_j-1\ge-1$，故 $\varphi(y_j)\le v_j-1$。所以
$$
T(\varphi)\ge A+B-\sum_i a_iu_i-\sum_j b_jv_j=\min_z C_\lambda(z).
$$
结合已证明的反向界和命题 34.1 得 (34.3)。若某一列表为空，零配对最优且常数函数 $+1$ 或 $-1$ 达到同值，无需在空表上取最大值。

## 34.3 何时干脆不搬

距离超过 $2/\lambda$ 的配对在最优方案里不会使用：每搬一单位得付 $\lambda d_{ij}>2$，而释放这一单位、使两端都留下一单位，代价只增加 $2$。等于 $2/\lambda$ 时有无搬运同价。反过来，距离低于阈值只说明该配对有潜在节省，不说明最优方案一定选择它；因为同一质量一旦配给更近的另一端，就不能再被用一次。

**例题 34.3（剩余质量也有代价）。** 若只有 $a[x]-b[y]$，设 $m=\min(a,b)$。唯一变量 $z$ 在 $[0,m]$ 上，公式 (34.2) 为 $a+b+(\lambda|x-y|-2)z$。因此
$$
\mathcal F_\lambda(a[x]-b[y])
=a+b-m\,\max(2-\lambda|x-y|,0).
$$
例如 $a=3,b=2$ 且两点相距 $1$、$\lambda=1$ 时，运两单位费用为 $2$，剩一个单位费用为 $1$。它的平坦范数便为 $3$，不是 $2$；后者漏算了无法配对的质量。

## 习题

[查看本章题解](SOLUTIONS.md#第三十四章)

<div data-mb-exercise="ch34-ex01">

**练习 34.1。** 对 $T=3[0]-2[1]$，求 $\mathcal F_\lambda(T)$ 随 $\lambda>0$ 的分段函数；说明在哪个阈值存在不同搬运量的最优解。

</div>

<div data-mb-exercise="ch34-ex02">

**练习 34.2。** 取 $\lambda=1$，正点为 $0,4$，负点为 $1,10$，质量皆一。找出最优配对，写出一个满足双约束且给出最优下界的具体测试函数（可先写四点的函数值）。

</div>

<div data-mb-exercise="ch34-ex03">

**练习 34.3。** 取 $\lambda=1$，正单位点为 $0,3/5$，负单位点为 $2/5,9/10$。说明“每次先选最近的一对”怎样给出次优方案，并用配对和测试函数各一个证书算出确切最优值。

</div>

<div data-mb-exercise="ch34-ex04">

**练习 34.4。** 取 $\lambda=1$，只在 $0$ 有一单位正质量，在 $2/5$ 和 $3/5$ 各有一单位负质量。写出全部最优配对量。为何一个低于阈值的配对也可能完全不用？

</div>

<div data-mb-exercise="ch34-ex05">

**练习 34.5。** 对固定的有限点质量，证明 $\lambda\mapsto\mathcal F_\lambda(T)$ 是非减、分段仿射的凹函数。若 $D_t(x)=tx$ 且 $t>0$，比较 $\mathcal F_\lambda((D_t)_\#T)$ 与 $\mathcal F_{\lambda t}(T)$。

</div>
