# 第一百六十章　复形张量积与有限维 Künneth 公式

当两个有限余链复形各自包含不同次数的线性空间时，可以将它们的张量积按照次数之和重新组织，形成一个新的复形。这样的构造不仅需要决定各空间怎样张量相乘，还需要给两个方向上的微分配上合适的交替符号，才能保证连续两次微分为零。本章从这个符号规则建立张量积复形，再利用上一章的有限维同伦分裂证明，它的上同调直接由两个原复形的上同调张量积组成，并给出相应的维数乘积恒等式。

## 160.1 总张量积复形的微分

设 $C^\bullet,D^\bullet$ 为数域 $\mathbb F$ 上的有限维余链复形（本章取 $\mathbb F=\mathbb R$ 或 $\mathbb C$），在有限次数范围外约定空间为零。定义总张量积复形的第 $n$ 次空间为
$$
(C\otimes D)^n=\bigoplus_{p+q=n}C^p\otimes D^q.
$$
每个和都是有限直和。对齐次向量 $x\in C^p,y\in D^q$，定义微分
$$
d_T(x\otimes y)=d_Cx\otimes y+(-1)^p x\otimes d_D y,
\tag{160.1}
$$
并线性延拓到各次数的直和中。两个求和项的总次数均比原向量增加一。

**命题160.1。** (160.1) 定义的微分满足 $d_T^2=0$。

**证明。** 对齐次纯张量 $x\otimes y$，分别作用两个微分项。由于 $d_Cx$ 的次数是 $p+1$，
$$
\begin{aligned}
d_T^2(x\otimes y)
={}&d_C^2x\otimes y+(-1)^{p+1}d_Cx\otimes d_Dy\\
&+(-1)^p d_Cx\otimes d_Dy+(-1)^{2p}x\otimes d_D^2y=0.
\end{aligned}
$$
第一和第四项分别因两个原复形的微分平方为零而消失，中间两项因符号相反而抵消。因此在纯张量上成立，线性延拓到整个直和空间即得结论。$\square$

交替符号是必要的。如果简单定义 $d(x\otimes y)=d_Cx\otimes y+x\otimes d_Dy$，连续两次微分一般会留下 $2d_Cx\otimes d_Dy$，在实数或复数域上不一定为零。因此不能把张量积微分仅看成没有次数信息的普通算子和。

## 160.2 可缩复形的张量积

上一章证明数域上的有限维正合复形均可缩，即存在次数降低映射 $h$，使 $dh+hd=I$。

**命题160.2。** 若 $C^\bullet$ 可缩而 $D^\bullet$ 任意，则 $C^\bullet\otimes D^\bullet$ 可缩。若 $D^\bullet$ 可缩而 $C^\bullet$ 任意，同样成立。

**证明。** 第一种情形，设 $h_C$ 为 $C$ 的收缩同伦，令 $H(x\otimes y)=h_Cx\otimes y$。对于齐次 $x\in C^p$，有
$$
\begin{aligned}
d_TH(x\otimes y)&=d_Ch_Cx\otimes y+(-1)^{p-1}h_Cx\otimes d_Dy,\\
Hd_T(x\otimes y)&=h_Cd_Cx\otimes y+(-1)^p h_Cx\otimes d_Dy.
\end{aligned}
$$
相加时第二项与第四项抵消，剩下 $(d_Ch_C+h_Cd_C)x\otimes y=x\otimes y$。所以 $d_TH+Hd_T=I$。

第二种情形，设 $h_D$ 为 $D$ 的收缩同伦，定义 $K(x\otimes y)=(-1)^p x\otimes h_Dy$。则
$$
\begin{aligned}
d_TK(x\otimes y)&=(-1)^p d_Cx\otimes h_Dy+x\otimes d_Dh_Dy,\\
Kd_T(x\otimes y)&=(-1)^{p+1}d_Cx\otimes h_Dy+x\otimes h_Dd_Dy.
\end{aligned}
$$
同理相加得到 $x\otimes(d_Dh_D+h_Dd_D)y=x\otimes y$。两种情形均构造了所需收缩同伦。$\square$

注意第二个因子的收缩同伦需要带上 $(-1)^p$，与总微分的次数符号相互协调。如果漏掉该符号，不一定会得到恒等抵消关系。

## 160.3 有限维 Künneth 同构

**定理160.3（数域上的有限维 Künneth 公式）。** 对任意整数 $n$，
$$
H^n(C^\bullet\otimes D^\bullet)
\cong\bigoplus_{p+q=n}H^p(C)\otimes H^q(D).
\tag{160.2}
$$
这一同构可由自然映射 $[x]\otimes[y]\mapsto[x\otimes y]$ 实现，其中 $x,y$ 分别为两复形中的闭代表。

**证明。** 首先验证自然映射定义良好。若 $d_Cx=d_Dy=0$，从 (160.1) 得 $d_T(x\otimes y)=0$。若 $x$ 换成 $x+d_Ca$，其与原像张量的差为 $d_Ca\otimes y=d_T(a\otimes y)$，所以上同调类不变。若 $y$ 换成 $y+d_Db$，相差 $x\otimes d_Db=(-1)^p d_T(x\otimes b)$，因为 $d_Cx=0$，故同样不变。所述对应在两个上同调变量中是双线性的（因为张量积本身双线性），于是诱导右侧各个张量积空间到左侧的线性映射，再对各 $p+q=n$ 求直和得到 $\Phi_n$。

为证明它是同构，使用第159章的有限维分裂：对每个次数选补空间，使
$$
C^\bullet\cong H_C^\bullet\oplus N_C^\bullet,\qquad
D^\bullet\cong H_D^\bullet\oplus N_D^\bullet.
$$
这是复形的线性同构：$H_C,H_D$ 是由选定的上同调代表空间组成的零微分复形，$N_C,N_D$ 是由各次数 $B^j\oplus L^j$ 组成的子复形；由微分将 $L^j$ 同构映到 $B^{j+1}$，并消去 $B^j$，知这些子空间确实在微分下保持。上一章构造的同伦限制到 $N_C,N_D$，分别给出 $dh+hd=I$，所以它们均可缩。

将两个直和取张量积并展开，总复形分裂为四个子复形的直和
$$
(H_C\otimes H_D)\oplus
(H_C\otimes N_D)\oplus
(N_C\otimes H_D)\oplus
(N_C\otimes N_D).
$$
它们确为子复形，因为两个因子的各子复形分别在相应微分下保持。后三个至少含有一个可缩因子，由命题160.2，它们均可缩，故上同调为零。第一个子复形的微分完全为零，所以它在总次数 $n$ 上的上同调等于
$$
\bigoplus_{p+q=n} H_C^p\otimes H_D^q.
$$
直和复形的核与像逐分量计算，故其上同调也按分量直接作直和。再由 $H_C^p$ 与 $H^p(C)$、$H_D^q$ 与 $H^q(D)$ 的代表空间同构，得到 (160.2)。

最后，以上证明中来自第一个直和分量的对应正是将选定代表空间里的闭向量张量相乘后取类。在上同调变量上，它与先前构造的 $\Phi_n$ 相同。因此所述自然映射即为同构；虽然证明使用了补空间选择，这个映射自身并不需要选择这些补空间来定义。$\square$

这是一条有限维数域上的结论。对于一般系数环，复形各次数空间未必能像数域上的向量空间那样分裂，因而本证明不能直接推广。

## 160.4 维数与 Euler 交替和

记 $b_j(C)=\dim H^j(C)$、$b_j(D)=\dim H^j(D)$。由 (160.2)，有
$$
b_n(C\otimes D)=\sum_{p+q=n}b_p(C)b_q(D).
\tag{160.3}
$$
也就是说，张量积的上同调维数序列是两个原维数序列的离散卷积。若定义有限 Laurent 多项式
$$
P_C(t)=\sum_j b_j(C)t^j,\qquad
P_D(t)=\sum_j b_j(D)t^j,
$$
则 (160.3) 等价于 $P_{C\otimes D}(t)=P_C(t)P_D(t)$。特别在 $t=-1$ 处，Euler 交替和满足
$$
\chi(C\otimes D)=\chi(C)\chi(D).
\tag{160.4}
$$
这也可以从链空间本身的维数乘积公式及 Euler–Poincaré 恒等式另行验证。如果某个因子的上同调全为零，(160.3) 立即说明张量积的上同调全为零，与该因子可缩及命题160.2 一致。

## 习题

<div data-mb-exercise="ch160-ex01">

**160.1** 设齐次向量 $x\in C^1$、$y\in D^1$，直接使用 (160.1) 计算 $d_T^2(x\otimes y)$ 的四项，并验证中间两项的符号相反。

</div>

<div data-mb-exercise="ch160-ex02">

**160.2** 令 $C^\bullet$ 为次数零、一之间的复形 $\mathbb R\xrightarrow{I}\mathbb R$，而 $D^\bullet$ 仅在次数二为 $\mathbb R$，所有微分零。写出总张量积的非零空间和微分，直接验证其上同调全为零。

</div>

<div data-mb-exercise="ch160-ex03">

**160.3** 对两个完全由零微分构成的有限复形，设 $C$ 仅在次数零、一分别为 $\mathbb R^2,\mathbb R$，$D$ 仅在次数零、一分别为 $\mathbb R,\mathbb R^3$。求总张量积各次数的空间维数与上同调维数。

</div>

<div data-mb-exercise="ch160-ex04">

**160.4** 若两个有限复形的上同调维数序列（次数从零开始）分别为 $(1,2,0)$ 与 $(2,0,1)$，使用 Künneth 公式求它们总张量积的各次上同调维数，并验证 Euler 交替和乘法公式。

</div>

<div data-mb-exercise="ch160-ex05">

**160.5** 假设闭向量 $x\in C^p$、$y\in D^q$，且 $x$ 的上同调类为零，即 $x=d_Ca$。直接证明 $x\otimes y$ 在总张量积复形中是恰当向量，再说明若改为 $y$ 恰当且 $x$ 闭，需出现怎样的符号。

</div>
