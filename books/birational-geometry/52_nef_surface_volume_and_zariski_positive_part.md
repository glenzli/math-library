# 第五十二章　曲面除子的体积与 Zariski 分解正部

第十八、十九章在有效曲面除子上建立了 Zariski 分解，并用无穷近爆破的单项式模型发现，即使除子本身自交为零，截面数仍可呈二次增长。现在把这个例子推广为一般的曲面体积定理：真正控制其首项的是非负交数的正部，而不是含有固定负部的整个除子。证明还会显示，分母导致的不同倍数取整不会改变二次首项。

## 52.1 体积与三个必要的经典输入

全章在复数域上的光滑连通射影曲面 $X$ 工作，$D$ 为 Cartier 除子，记 $h^i(A)=\dim_\mathbb C H^i(X,\mathcal O_X(A))$。定义

$$
 \operatorname{vol}_X(D)=\limsup_{m\to\infty}
             \frac{2h^0(mD)}{m^2}.
 \tag{52.1}
$$

这里维数为二，因而分子乘 $2=2!$。高维的渐近体积一般不能用普通自交直接代替。为了在本章完整推出曲面公式，明确使用三个标准外部输入：

- 光滑射影曲面的 Riemann–Roch：$\chi(A)=\chi(\mathcal O_X)+\tfrac12 A\cdot(A-K_X)$。
- Serre 对偶：$h^2(A)=h^0(K_X-A)$。
- 复光滑射影曲面上的 Kodaira 消失：若 $B$ ample，则 $H^i(X,\mathcal O_X(K_X+B))=0$ 对 $i>0$ 成立。

此外，使用 ample 加 nef 仍 ample 的性质（在曲面上也可由 Nakai–Moishezon 判据，即正自交及与每条不可约曲线交数为正，得到）。Nef 除子是与每条不可约曲线交数非负的除子，其平方非负；等价地，它的数值类在 ample 锥的闭包。这里不从这些输入去证明任意高维或任意特征下的消失定理。

## 52.2 带固定平移的 nef 除子渐近

**定理 52.1。** 设 $Q$ 为 nef 整数 Cartier 除子，$B$ 为任意固定整数 Cartier 除子。则

$$
 \boxed{h^0(kQ+B)=\frac{Q^2}{2}k^2+O(k)}
 \qquad(k\to\infty).
 \tag{52.2}
$$

若 $Q$ 数值平凡，则甚至 $h^0(kQ+B)=O(1)$。

**证明。** 先取一个充分大的整 ample 除子 $A$，使 $A-B$ 线性等价于有效除子，且 $A-K_X$ ample。用 $A-B$ 的某个非零截面相乘得到单射，故

$$
 h^0(kQ+B)\le h^0(kQ+A).
$$

由于 $kQ+A-K_X$ ample，Kodaira 消失给 $h^i(kQ+A)=0$ 对 $i>0$ 成立。Riemann–Roch 给上界

$$
 h^0(kQ+A)=\chi(\mathcal O_X)
  +\tfrac12(kQ+A)\cdot(kQ+A-K_X)
  =\tfrac12 Q^2 k^2+O(k).
 \tag{52.3}
$$

若 $Q^2=0$，上界已足以证明 (52.2)，因为 $h^0$ 非负。若 $Q^2>0$，任取 ample 除子 $H$，有 $Q\cdot H>0$（由 nef 性及 Hodge 指标定理，若与 $H$ 正交则平方非正；或用 ample 锥内积判据）。当 $k$ 大时 $(K_X-kQ-B)\cdot H<0$，因此该类不可能是有效除子，$h^0(K_X-kQ-B)=0$。由 Serre 对偶及 Riemann–Roch，

$$
 h^0(kQ+B)=\chi(kQ+B)+h^1(kQ+B)
 \ge \tfrac12Q^2k^2+O(k).
 \tag{52.4}
$$

结合 (52.3) 得 (52.2)。若 $Q$ 数值平凡，则 Riemann–Roch 上界 (52.3) 完全不随 $k$ 变化，给出更强的有界性。证毕。

注意 (52.2) 没有假设 $Q$ 的某个倍数无基点。特别地，正的二次首项不排除每个倍数都有固定曲线；这将在下一章成为具体的非有限生成例子。

## 52.3 Zariski 正部的体积公式

**定理 52.2。** 设 $D$ 为有效整数 Cartier 除子，其第十八章的 Zariski 分解为

$$
 D=P+N,
$$

其中 $P$ 为 nef 有理除子、$N$ 为有效负定有理除子，且 $P$ 与 $N$ 的分量正交。则极限存在，且

$$
 \boxed{\operatorname{vol}_X(D)=
       \lim_{m\to\infty}\frac{2h^0(mD)}{m^2}=P^2.}
 \tag{52.5}
$$

**证明。** 由第十九章定理 19.1，每个整数次数都有精确线性同构

$$
 H^0(mD)=s_{\lceil mN\rceil}\,H^0(\lfloor mP\rfloor).
$$

这里等号按典范截面乘法识别；向上和向下取整均逐分量进行。选 $q>0$ 清除 $P,N$ 的系数分母，将任意正整数写成 $m=kq+s$，其中 $0\le s<q$。因此

$$
 \lfloor mP\rfloor=k(qP)+\lfloor sP\rfloor.
 \tag{52.6}
$$

对每个固定余数 $s$，$Q=qP$ 是 nef 整数除子，$B_s=\lfloor sP\rfloor$ 固定。用定理 52.1 得

$$
 h^0(mD)=\frac{(qP)^2}{2}k^2+O_s(k).
$$

只有有限种余数 $s$，故误差可以统一取 $O(k)$。用 $qk=m-s$ 得

$$
 h^0(mD)=\frac{P^2}{2}m^2+O(m).
 \tag{52.7}
$$

由 (52.1) 得真正的极限即 $P^2$。证毕。

由于 $P\cdot N=0$，有 $D^2=P^2+N^2$。若负部非零，负定性给 $N^2<0$，于是 $\operatorname{vol}_X(D)>D^2$。反过来若负部为零，则体积恰为整个除子的平方。一般不能仅用 $D^2>0$ 作为所有截面渐近结论的替代品；此处体积定理是在有效除子已具备 Zariski 分解的明确范围内证明。

## 52.4 点爆破上的体积不变性

设 $\pi:Y\to X$ 为一个光滑点的爆破，例外曲线 $E$，任意 Cartier 除子 $D$。由拉回截面、余维一无极点延拓，得到对任意整数 $m>0$,

$$
 H^0(Y,m\pi^*D)\simeq H^0(X,mD).
$$

所以 $\operatorname{vol}_Y(\pi^*D)=\operatorname{vol}_X(D)$。此外对整数 $b\ge0$，

$$
 H^0(Y,m(\pi^*D+bE))\simeq H^0(X,mD).
 \tag{52.8}
$$

事实上，拉回部分在无穷小例外曲线上的交数为零，但 $(m\pi^*D+mbE)\cdot E=-mb$。任何有效同类除子若写为 $aE+B$ 且 $B$ 不含 $E$，则 $-mb=-a+B\cdot E\ge-a$，所以 $a\ge mb$。每个截面均可且必须先除去 $mbE$；这与拉回同构合成即得 (52.8)。于是加上任意非负例外系数也不改体积。这里没有把减去正例外系数误当成同一性质，减去例外除子要求原截面在爆破中心满足消失条件，通常会减少体积。

## 52.5 两个具体检验

在平面爆破一点得到 $Y$，以 $H$ 为直线拉回，$E$ 为例外曲线，$H^2=1,E^2=-1,H\cdot E=0$。取 $D=aH+bE$，其中 $a,b$ 为非负整数。$P=aH$ 为 nef，$N=bE$ 满足负定正交，所以

$$
 \operatorname{vol}_Y(D)=a^2,\qquad D^2=a^2-b^2 .
$$

特别地，即使 $b>a$ 令自交为负，只要 $a>0$，它依然有正体积。由 (52.8) 直接计数，$h^0(mD)=\binom{ma+2}{2}$，与正部平方一致。

在第十九章的两次无穷近爆破中 $D\sim H-e_2$，$P\sim H-\tfrac12e_1-\tfrac12e_2$，$N=\tfrac12F$。计算得 $D^2=0,P^2=1/2,N^2=-1/2$。定理 52.2 得体积 $1/2$，与第十九章分别对偶数和奇数次数的精确计数相符。因此取整使每个次数的低阶项不同，却不会改变其二次增长率。

## 习题

<div data-mb-exercise="ch52-ex01">

**练习 52.1。** 对 $\mathbb P^2$ 上 $Q=2H,\ B=-3H$，直接计算 $h^0(kQ+B)$（$k$ 充分大），核对 (52.2) 的二次首项。

</div>

<div data-mb-exercise="ch52-ex02">

**练习 52.2。** 在 $\mathbb P^2$ 一点爆破上取 $D=2H+3E$，求 $P,N,D^2,\operatorname{vol}(D)$ 和任意 $m>0$ 的截面数。

</div>

<div data-mb-exercise="ch52-ex03">

**练习 52.3。** 在同一个爆破上取 $D=2H-E$，证明它是 nef，利用定理求体积，再用平面多项式独立验证首项。

</div>

<div data-mb-exercise="ch52-ex04">

**练习 52.4。** 在第十九章的无穷近爆破例中，计算 $q=2$ 的两个余数类对应的 (52.6)，并说明两个余数类有相同体积。

</div>

<div data-mb-exercise="ch52-ex05">

**练习 52.5。** 设 $Q$ 是 nef 数值平凡除子，利用定理 52.1 的上界推导任意固定 $B$ 的 $h^0(kQ+B)$ 有界。说明这与 $Q$ 具有非零截面与否没有必然矛盾。

</div>

[查看本章题解](SOLUTIONS.md#第五十二章)
