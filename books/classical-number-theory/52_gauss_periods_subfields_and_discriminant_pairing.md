# 第五十二章　高斯周期与圆分子域：一张只含陪集的乘积表怎样给出判别式

上一章的二次 Gauss 和把圆分域中的自同构符号编码为一个平方根，因此能够显式写出唯一的二次子域。但如果目标换成次数为三、四或其他整除 $p-1$ 的子域，只有二次字符便不再够用。高斯周期采取另一种组织方式：将单位根按乘法群一个子群的陪集分组，逐个取有限和。Galois 群只会循环移动这些陪集，使周期的最小多项式和子域直接可见。周期之间的乘积也可以按域元素的加法分类为有限整数计数；而迹配对竟具有一个极其简单的置换矩阵形式。我们将由此证明周期基的判别式，并计算一个具体的三次实子域例子。

## 52.1 陪集分组的周期与固定域

令 $p$ 是奇素数，$\zeta$、$K=\mathbb Q(\zeta)$ 与 Galois 自同构记号沿用[上一章](51_cyclotomic_gauss_sum_and_quadratic_reciprocity.md)。设 $h$ 为 $p-1$ 的正因子，$k=(p-1)/h$。固定 $\mathbb F_p^\times$ 的一生成元 $g$，令 $H$ 为阶 $k$ 的子群，故
$$
 H=\langle g^h\rangle,\qquad
 C_i=g^iH\quad(i\in\mathbb Z/h\mathbb Z).
$$
这 $h$ 个陪集彼此不交，每个有 $k$ 个元素，覆盖全部非零元素。定义高斯周期
$$
 \eta_i=\sum_{a\in C_i}\zeta^a\in\mathbb Z[\zeta].
 \tag{52.1}
$$
指数取模 $p$ 的任意整数代表，值不变。由其定义，
$$
 \sigma_{g^t}(\eta_i)=\eta_{i+t},\qquad
 \sum_{i=0}^{h-1}\eta_i=-1.
 \tag{52.2}
$$
后一式使用全部 $p$ 个单位根之和为零。

**命题。** 各周期 $\eta_i$ 两两不同，且对每个 $i$ 有
$$
 L:=\mathbb Q(\eta_i)=K^H,\qquad [L:\mathbb Q]=h.
 \tag{52.3}
$$
它在 $\mathbb Q$ 上的最小多项式为
$$
 P(T)=\prod_{i=0}^{h-1}(T-\eta_i)\in\mathbb Z[T].
 \tag{52.4}
$$

**证明。** 若 $\eta_i=\eta_j$ 且 $i\ne j$，把两陪集对应的指数选为 $1,\ldots,p-1$ 内的代表，构造
$$
 F(T)=\sum_{a\in C_i}T^a-\sum_{b\in C_j}T^b .
$$
因陪集不交，$F$ 是非零整数系数多项式，次数至多 $p-1$，其常数项为零。假设 $\eta_i=\eta_j$ 则 $F(\zeta)=0$，于是最小多项式 $\Phi_p(T)=1+\cdots+T^{p-1}$ 整除 $F$。由次数知 $F$ 必为 $\Phi_p$ 的常数倍（或者零多项式），但其常数项为零迫使常数倍为零，矛盾。所以周期两两不同。

根据 (52.2)，稳定任一周期的 Galois 自同构恰是对应的子群 $H$。Galois 对应给出固定域正是 $\mathbb Q(\eta_i)$，次数等于轨道大小 $h$。周期的不同共轭恰为全部 $\eta_j$，故 (52.4) 是其最小多项式，系数在 $\mathbb Q$ 内。各 $\eta_i$ 是代数整数，因为它们是单位根的有限和；故多项式系数同时为代数整数。一个有理代数整数必为整数：将有理数写成互素整数比，代入首一整数多项式并通分，可见分母必须整除分子的一次幂，因互素性分母只能为一。因此 $P(T)$ 的系数为整数。证毕。

这说明高斯周期没有仅仅落在一个固定域之内；它实际上生成整个所需固定域，而不用另外寻找本原元。若 $h=2$，两个周期分别对应平方与非平方，二者差就是上一章的 $\tau_p$，且和为 $-1$，与二次子域构造吻合。

## 52.2 周期的乘法怎样转为有限域计数

对任意 $i,j,\ell\in\mathbb Z/h\mathbb Z$，定义整数
$$
 N_{ij}^{\ell}=\#\{(a,b)\in C_i\times C_j:a+b=u\},
 \qquad u\text{ 是任取的 }C_\ell\text{ 中元素}.
$$
这个数与 $u$ 的选取无关：若 $u'=tu$，$t\in H$，则同时乘 $t$ 给出从原来满足 $a+b=u$ 的有序对到满足 $ta+tb=u'$ 的有序对的双射，因为乘以 $H$ 的元素保持每个陪集。另记
$$
 N_{ij}^{0,\mathrm{sum}}
 =\#\{(a,b)\in C_i\times C_j:a+b=0\}
 =\begin{cases}k,&C_j=-C_i,\\0,&C_j\ne-C_i.\end{cases}
$$
为区分，$N_{ij}^{0}$ 沿用上标零时指非零和落在陪集 $C_0=H$ 中对某个固定元素的计数，而 $N_{ij}^{0,\mathrm{sum}}$ 才表示和为零。

**命题（周期乘法）。** 对任意 $i,j$，
$$
 \boxed{\eta_i\eta_j=N_{ij}^{0,\mathrm{sum}}
             +\sum_{\ell=0}^{h-1}N_{ij}^{\ell}\eta_\ell.}
 \tag{52.5}
$$
**证明。** 直接展开两个有限和：
$$
 \eta_i\eta_j=\sum_{a\in C_i,b\in C_j}\zeta^{a+b}.
$$
和为零的有序对各贡献一。对任意非零 $u\in C_\ell$，贡献为 $N_{ij}^\ell\zeta^u$；按所有 $u$ 分组求和即得式 (52.5)。证毕。

产品中的常数项可以用 $\sum_\ell\eta_\ell=-1$ 改写为纯周期的线性组合。因各系数为整数，这已经说明周期的整数张成空间在乘法下闭合，且含有一。我们将在下一节证明这些周期本身在有理数域上线性无关，从而这个空间确实给出域中的一个阶（含一且在加法群上是满秩格的子环）。但这里不直接断言它是整个代数整数环；最大性的判定还需要独立的整数环论证。

## 52.3 迹配对和基判别式

记 $t_0\in\mathbb Z/h\mathbb Z$ 为 $-1$ 所在的陪集下标，即 $-1\in C_{t_0}$。因 $(-1)^2=1\in H$，有 $2t_0=0$。特别地，$C_j=-C_i$ 当且仅当 $j=i+t_0$。

**定理。** 高斯周期 $\eta_0,\ldots,\eta_{h-1}$ 构成 $L=K^H$ 的 $\mathbb Q$-基，其迹配对为
$$
 \boxed{\operatorname{Tr}_{L/\mathbb Q}(\eta_i\eta_j)
       =p\,\mathbf1_{\{j=i+t_0\}}-k.}
 \tag{52.6}
$$
此基的判别式绝对值为 $p^{h-1}$。

**证明。** 首先在 $K$ 中计算单位根的迹：
$$
 \operatorname{Tr}_{K/\mathbb Q}(\zeta^u)=
 \begin{cases}p-1,&u=0,\\-1,&u\ne0\text{ 模 }p.\end{cases}
$$
因为对 $u=0$，全部 $p-1$ 个自同构作用于一；对非零 $u$，$\{bu:b\in\mathbb F_p^\times\}$ 遍历非零余数，所有共轭之和为负一。于是按乘积计数，
$$
 \operatorname{Tr}_{K/\mathbb Q}(\eta_i\eta_j)
 =(p-1)N_{ij}^{0,\mathrm{sum}}-(k^2-N_{ij}^{0,\mathrm{sum}})
 =pN_{ij}^{0,\mathrm{sum}}-k^2.
$$
对属于 $L$ 的元素，迹的传递性给
$\operatorname{Tr}_{K/\mathbb Q}(x)=k\operatorname{Tr}_{L/\mathbb Q}(x)$，因为 $K/L$ 次数为 $k$，而 $\operatorname{Tr}_{K/L}(x)=kx$。于是除以 $k$ 便得到 (52.6)。

令 $P$ 是置换矩阵 $P_{ij}=\mathbf1_{\{j=i+t_0\}}$，$J$ 为 $h$ 阶全一矩阵。式 (52.6) 的整个迹矩阵为 $A=pP-kJ$。置换 $P$ 保持常数方向与其正交补，在常数方向上的特征值为一；$J$ 在常数方向上特征值为 $h$，在常数补空间上为零。于是
$$
 A\mathbf1=(p-kh)\mathbf1=\mathbf1,\qquad
 A|_{\mathbf1^\perp}=pP|_{\mathbf1^\perp}.
$$
因为 $P$ 可逆，$A$ 也可逆。若某个非零有理系数线性组合 $\sum_i a_i\eta_i=0$，两边分别乘 $\eta_j$ 并取迹，会得到 $A(a_i)_i=0$，与可逆性矛盾。故这 $h$ 个周期线性无关；由 $[L:\mathbb Q]=h$，它们构成所需基。

最后取上述常数方向和补空间的分解，得到
$$
 \det A=p^{h-1}\det(P|_{\mathbf1^\perp})
       =p^{h-1}\det P.
$$
这是周期基的判别式，绝对值恰为 $p^{h-1}$，符号等于相应平移置换的符号。证毕。

如果 $-1\in H$，则 $t_0=0$，$P=I$，判别式为正，此时全部周期被复共轭固定而为实数；若 $-1\notin H$，则 $t_0$ 为非零的二阶元素，$h$ 必为偶数且该平移由 $h/2$ 个交换组成，判别式符号为 $(-1)^{h/2}$，也符合实嵌入与成对复嵌入的通常判别式符号规则。这里计算的是**周期基的判别式**；若要认定它等于域自身最大整数环的判别式，必须另外证明该周期基是整基。

## 52.4 一个三次实子域的精确例子

取 $p=7,h=3,k=2$，则 $H=\{1,-1\}$。选乘法群生成元 $g=3$，陪集为
$$
 C_0=\{\pm1\},\quad C_1=\{\pm3\},\quad C_2=\{\pm2\}.
$$
令
$$
 \alpha=\zeta+\zeta^{-1},\quad
 \beta=\zeta^3+\zeta^{-3},\quad
 \gamma=\zeta^2+\zeta^{-2}.
$$
此时 $\alpha+\beta+\gamma=-1$。直接相乘或使用式 (52.5)，得到
$$
 \begin{aligned}
 \alpha^2&=2+\gamma,&\beta^2&=2+\alpha,&\gamma^2&=2+\beta,\\
 \alpha\beta&=\beta+\gamma,&
 \beta\gamma&=\alpha+\gamma,&
 \gamma\alpha&=\alpha+\beta.
 \end{aligned}
$$
例如 $\alpha\beta$ 展开得到指数 $4,-2,2,-4$，模七化为 $\pm3,\pm2$，所以等于 $\beta+\gamma$。其余关系以同样方式核对。于是
$$
 \alpha\beta+\beta\gamma+\gamma\alpha
 =2(\alpha+\beta+\gamma)=-2,
$$
同时 $\alpha\beta\gamma=(\beta+\gamma)\gamma
   =(\alpha+\gamma)+(2+\beta)=1$。故三者公共最小多项式为
$$
 (T-\alpha)(T-\beta)(T-\gamma)
 =T^3+T^2-2T-1.
$$
这里无需另外寻找三次多项式的有理根来证明不可约，因为周期的不同 Galois 共轭已经证明其次数恰为三。又因 $-1\in H$，其迹矩阵为 $7I-2J$，三个特征值为 $1,7,7$，所以周期基判别式为 $49$。这与该三次子域的实性及上一节一般绝对值公式完全吻合。

## 习题

<div data-mb-exercise="ch52-ex01">

在 $p=11$、$h=2$ 时，将高斯周期的和与差分别写出，并利用上一章 Gauss 和平方证明两个周期的共同最小多项式。

</div>

<div data-mb-exercise="ch52-ex02">

设 $p=13,h=3$，求 $k$，判断 $-1$ 是否属于阶 $k$ 子群 $H$，并计算周期基迹矩阵及判别式。

</div>

<div data-mb-exercise="ch52-ex03">

设 $p=7,h=2$，求 $t_0$ 与迹矩阵，计算周期基判别式的符号和绝对值。

</div>

<div data-mb-exercise="ch52-ex04">

对本章 $p=7,h=3$ 的周期 $\alpha,\beta,\gamma$，直接展开并核对 $\beta\gamma=\alpha+\gamma$、$\gamma^2=2+\beta$，再由此求三周期乘积。

</div>

<div data-mb-exercise="ch52-ex05">

对于任意 $p,h,k$，证明周期的整数线性张成空间包含单位元且在乘法下封闭。利用本章已证明的有理基性质，说明为什么它是固定子域中的一个阶，但尚不能直接断言它等于最大整数环。

</div>
