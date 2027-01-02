# 第一百六十章　余链复形的张量积与有限维 Künneth 公式

两个有限余链复形按总次数组织为张量积复形。其总微分由两个因子的微分及相应次数符号构成，并满足平方为零。本章由总微分构造张量积复形，并利用上一章的有限维同伦分裂证明，总上同调与各次上同调张量积的直和同构，并导出上同调维数卷积与 Euler 数乘法公式。

## 160.1 张量积复形的总微分

设 $C^\bullet,D^\bullet$ 为数域 $\mathbb F$ 上的有限维余链复形（本章取 $\mathbb F=\mathbb R$ 或 $\mathbb C$），在有限次数范围外约定空间为零。定义总张量积复形的第 $n$ 次空间为
$$
(C\otimes D)^n=\bigoplus_{p+q=n}C^p\otimes D^q.
$$
上述直和均为有限直和。对齐次向量 $x\in C^p,y\in D^q$，定义微分
$$
d_T(x\otimes y)=d_Cx\otimes y+(-1)^p x\otimes d_D y,
\tag{160.1}
$$
再线性延拓至各总次数空间。两个微分项的总次数均比原向量增加一。

**命题 160.1（总微分平方为零）。** (160.1) 定义的微分满足 $d_T^2=0$。

**证明。** 对齐次纯张量 $x\otimes y$，再次应用总微分。由于 $d_Cx$ 的次数是 $p+1$，
$$
\begin{aligned}
d_T^2(x\otimes y)
={}&d_C^2x\otimes y+(-1)^{p+1}d_Cx\otimes d_Dy\\
&+(-1)^p d_Cx\otimes d_Dy+(-1)^{2p}x\otimes d_D^2y=0.
\end{aligned}
$$
第一项和第四项分别由两个原复形的微分平方为零得零，中间两项的符号相反，故相消。因此在纯张量上成立，线性延拓到整个直和空间即得结论。$\square$

次数符号一般不能省略。如果简单定义 $d(x\otimes y)=d_Cx\otimes y+x\otimes d_Dy$，相应微分的平方通常包含 $2d_Cx\otimes d_Dy$，在实数或复数域上不一定为零。故总微分必须考虑次数符号。

## 160.2 可缩复形的张量积

上一章证明数域上的有限维正合复形均可缩，即存在次数降低映射 $h$，使 $dh+hd=I$。

**命题 160.2（可缩因子的张量积）。** 若 $C^\bullet$ 可缩而 $D^\bullet$ 任意，则 $C^\bullet\otimes D^\bullet$ 可缩。若 $D^\bullet$ 可缩而 $C^\bullet$ 任意，同样成立。

**证明。** 在第一种情形中，设 $h_C$ 为 $C$ 的收缩同伦，令 $H(x\otimes y)=h_Cx\otimes y$。对于齐次 $x\in C^p$，有
$$
\begin{aligned}
d_TH(x\otimes y)&=d_Ch_Cx\otimes y+(-1)^{p-1}h_Cx\otimes d_Dy,\\
Hd_T(x\otimes y)&=h_Cd_Cx\otimes y+(-1)^p h_Cx\otimes d_Dy.
\end{aligned}
$$
相加后两个含第二因子微分的交叉项相消，得到 $(d_Ch_C+h_Cd_C)x\otimes y=x\otimes y$。所以 $d_TH+Hd_T=I$。

在第二种情形中，设 $h_D$ 为 $D$ 的收缩同伦，定义 $K(x\otimes y)=(-1)^p x\otimes h_Dy$。则
$$
\begin{aligned}
d_TK(x\otimes y)&=(-1)^p d_Cx\otimes h_Dy+x\otimes d_Dh_Dy,\\
Kd_T(x\otimes y)&=(-1)^{p+1}d_Cx\otimes h_Dy+x\otimes h_Dd_Dy.
\end{aligned}
$$
相加即得 $x\otimes(d_Dh_D+h_Dd_D)y=x\otimes y$。两种情形均构造了所需收缩同伦。$\square$

注意第二个因子的收缩同伦需要带上 $(-1)^p$，以抵消总微分的交叉项。省略该符号一般不能得到收缩同伦恒等式。

## 160.3 有限维 Künneth 同构

**定理 160.3（数域上的有限维 Künneth 公式）。** 对任意整数 $n$，
$$
H^n(C^\bullet\otimes D^\bullet)
\cong\bigoplus_{p+q=n}H^p(C)\otimes H^q(D).
\tag{160.2}
$$
这一同构可由自然映射 $[x]\otimes[y]\mapsto[x\otimes y]$ 实现，其中 $x,y$ 分别为两复形中的闭代表。

**证明。** 首先验证自然映射定义良好。若 $d_Cx=d_Dy=0$，从 (160.1) 得 $d_T(x\otimes y)=0$。若 $x$ 换成 $x+d_Ca$，相应像的差为 $d_Ca\otimes y=d_T(a\otimes y)$，所以上同调类不变。若 $y$ 换成 $y+d_Db$，相差 $x\otimes d_Db=(-1)^p d_T(x\otimes b)$，因为 $d_Cx=0$，故同样不变。该对应关于两个上同调变量双线性（因为张量积本身双线性），于是诱导右侧各个张量积空间到左侧的线性映射，将各 $p+q=n$ 直和合成为 $\Phi_n$。

为证明它是同构，利用第159章的有限维复形分裂：对每个次数选补空间，使
$$
C^\bullet\cong H_C^\bullet\oplus N_C^\bullet,\qquad
D^\bullet\cong H_D^\bullet\oplus N_D^\bullet.
$$
这是复形的线性同构：$H_C,H_D$ 是由上同调代表空间构成的零微分复形，$N_C,N_D$ 是由各次数 $B^j\oplus L^j$ 组成的子复形；由微分将 $L^j$ 同构映至 $B^{j+1}$，且消去 $B^j$，故得到子复形。上一章构造的同伦限制到 $N_C,N_D$，分别给出 $dh+hd=I$，所以它们均可缩。

利用张量积对有限直和的分配性，总复形分裂为四个子复形的直和
$$
(H_C\otimes H_D)\oplus
(H_C\otimes N_D)\oplus
(N_C\otimes H_D)\oplus
(N_C\otimes N_D).
$$
这些直和分量均为子复形，因为两个因子的各子复形分别在相应微分下保持。后三个各含至少一个可缩因子，由命题160.2，它们均可缩，故上同调为零。第一个子复形的微分为零，所以它在总次数 $n$ 上的上同调等于
$$
\bigoplus_{p+q=n} H_C^p\otimes H_D^q.
$$
直和复形的核与像逐分量计算，故其上同调也分解为相应上同调空间的直和。再由 $H_C^p$ 与 $H^p(C)$、$H_D^q$ 与 $H^q(D)$ 的代表空间同构，得到 (160.2)。

最后，该分解同构在第一个直和分量上的作用为将选定代表空间里的闭向量张量相乘后取类。在上同调变量上，它与前面定义的 $\Phi_n$ 相同。因此所述自然映射即为同构；虽然证明使用了补空间选择，同构的定义与补空间选择无关。$\square$ 其自然性亦可直接验证：若 $F:C^\bullet\to C'^\bullet$、$G:D^\bullet\to D'^\bullet$ 为余链映射，因二者保次数并与微分交换，$F\otimes G$ 与 (160.1) 的总微分交换，即为总复形的余链映射。对闭代表 $x,y$，两种复合诱导的上同调类均为 $[F(x)\otimes G(y)]$，故自然同构与 $F,G$ 的诱导映射相容。

这里是在数域上证明的有限维结论。对于一般系数环，复形各次数空间未必能像数域上的向量空间那样分裂，因而本证明不能直接推广。

## 160.4 上同调维数卷积与 Euler 数乘法性

记 $b_j(C)=\dim H^j(C)$、$b_j(D)=\dim H^j(D)$。由 (160.2)，有
$$
b_n(C\otimes D)=\sum_{p+q=n}b_p(C)b_q(D).
\tag{160.3}
$$
即，张量积的上同调维数序列是两个原维数序列的离散卷积。若定义有限 Laurent 多项式
$$
P_C(t)=\sum_j b_j(C)t^j,\qquad
P_D(t)=\sum_j b_j(D)t^j,
$$
则 (160.3) 等价于 $P_{C\otimes D}(t)=P_C(t)P_D(t)$。特别在 $t=-1$ 处，Euler 交替和满足
$$
\chi(C\otimes D)=\chi(C)\chi(D).
\tag{160.4}
$$
这也可以从余链空间本身的维数乘积公式及 Euler–Poincaré 恒等式另行验证。如果某个因子的上同调全为零，(160.3) 可知张量积的上同调全为零，与该因子可缩及命题160.2 一致。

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
