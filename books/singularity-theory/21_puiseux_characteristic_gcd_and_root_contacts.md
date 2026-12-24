# 第二十一章　特征指数：根差哪一阶第一次不相等

同一曲支的几列根不是各自独立的级数，而是将同一个参数乘上不同单位根得到的。计算判别式时，真正起作用的是每一对根第一次分开的次数。把仍无法区分的旋转逐步缩小成一个个更小的循环群，可以不展开全部根差就算出这些次数；不同曲支的交数也能按同样的根差统计，但要用各支的共同投影来量阶。

## 21.1　特征指数只记使旋转群变小的项

取[上一章](20_convergent_puiseux_from_punctured_disk_monodromy.md)的一条本原分支，写 $x=t^m$ 与 $Y(t)=\sum_{j\ge1}c_jt^j$。对于形式参数，只要有相同的本原条件，下面的逐项计算也成立。本原在这里只要求 $\gcd(m,\{j:c_j\ne0\})=1$，等价于没有非恒等的 $m$ 次旋转保持整个 $Y$；若 $Y=0$，本原要求 $m=1$。

置 $g_0=m$。若 $g_{\ell-1}>1$，定义 $\beta_\ell$ 为使 $c_j\ne0$ 且 $g_{\ell-1}$ 不整除 $j$ 的最小 $j$，再置 $g_\ell=\gcd(g_{\ell-1},\beta_\ell)$。这项存在，否则支集每个指数都被 $g_{\ell-1}>1$ 整除，与本原冲突。新的 $g_\ell$ 是更小的正因子，且每次寻找的指数都比上一次大：先前所有非零指数满足旧整除条件，当然也满足新条件，而 $\beta_\ell$ 本身也被 $g_\ell$ 整除。故最终在有限步写出
$$
m=g_0>g_1>\cdots>g_h=1,
\qquad \beta_1<\cdots<\beta_h .
\tag{21.1}
$$
$\beta_\ell$ 称相对于该投影的特征指数（用参数 $t$ 的整数阶记）；$m=1$ 时列表为空。换同一投影下的另一初始根只将各非零系数乘单位根，不改变支集，因此也不改变这份数据。

**引理 21.1（接触的成组出现）。** 令 $\mu_g=\{\zeta:\zeta^g=1\}$。对 $\zeta\in\mu_{g_{\ell-1}}\setminus\mu_{g_\ell}$，
$$
\operatorname{ord}_t\bigl(Y(t)-Y(\zeta t)\bigr)=\beta_\ell .
\tag{21.2}
$$
所以和固定一列根相比，恰有 $g_{\ell-1}-g_\ell$ 列在参数阶 $\beta_\ell$ 第一次不同。

**证明。** 每个 $c_j\ne0$ 且 $j<\beta_\ell$ 的指数都是 $g_{\ell-1}$ 的倍数，故 $\zeta^j=1$，该项在差中消失。对 $\zeta\in\mu_{g_{\ell-1}}$，再满足 $\zeta^{\beta_\ell}=1$ 恰等价于 $\zeta\in\mu_{\gcd(g_{\ell-1},\beta_\ell)}=\mu_{g_\ell}$（由最大公约数的整数线性组合）。所以在指定的群差中，$\beta_\ell$ 项系数 $c_{\beta_\ell}(1-\zeta^{\beta_\ell})$ 非零，恰给首阶。所有这些群差穷尽非恒等旋转，数量如述。

## 21.2　从一行接触数算整体缺口

**定理 21.2（单支的判别式阶）。** 对这条分支的首一式 $F$，有
$$
\begin{split}
\operatorname{ord}_x\operatorname{Disc}_y F
  &=\sum_{\ell=1}^h(g_{\ell-1}-g_\ell)\beta_\ell,\\
\delta&=\frac{\sum_{\ell=1}^h(g_{\ell-1}-g_\ell)\beta_\ell-m+1}{2}.
\end{split}
\tag{21.3}
$$

**证明。** 首一多项式的判别式是全部无序根对的差平方的乘积，所以其 $x$ 阶是每个有序不同根对的差的 $x$ 阶之和。固定其中一列，将 $t$ 乘同一个单位根会置换全部根而不改变阶，因此各列的接触表相同。从固定一列向其余列求和，按 (21.2) 得到参数阶的和 $\sum_\ell(g_{\ell-1}-g_\ell)\beta_\ell$；每个 $x$ 阶是相应参数阶除以 $m$。固定列可以选 $m$ 次，故总和正好抵消该分母。单根时空积给判别式一，空列表也给零阶。

由[第十九章](19_trace_discriminants_and_the_plane_curve_milnor_formula.md)的迹格比较，形式单支的判别式阶等于 $2\delta+m-1$。对于 (20.3) 的解析环，解析与形式的缺口维数相同：将 $A,B$ 各自在 $\mathbb C\{x\}$ 的明确自由基伸到 $\mathbb C[[x]]$，包含仍由同一个满秩矩阵表示；其每个 Smith 因子为单位乘 $x$ 幂，单位在完成后仍是单位，长度（即因子阶之和）不变。两侧给的正是该形式参数构造中的分支环和正规化，故同一个 $\delta$ 也满足 (21.3)。

例如 $x=t^4,\ Y=t^6+t^7$。第六次项把四次单位根缩为二次单位根；第七次项再缩到恒等。与固定一列比较，两列在参数阶六分开，余下一列在参数阶七分开。于是判别式阶为 $2\cdot6+1\cdot7=19$，而不是将这三对都当作最低接触；正规化缺口为八。

## 21.3　两条曲支要逐对比较，不只看最贴近的一对

设两条不同分支 $C,D$ 的投影指数分别为 $m,n$。取 $M=\operatorname{lcm}(m,n)$，以 $x=s^M$ 同时写出 $C$ 的根 $Y_1(s),\ldots,Y_m(s)$ 与 $D$ 的根 $Z_1(s),\ldots,Z_n(s)$。各级数互不重合。对非零差用 $\operatorname{ord}_x=M^{-1}\operatorname{ord}_s$，而相同级数间的差阶取 $+\infty$。

**命题 21.3（跨支接触相加）。** 两支在原点的交数满足
$$
I_0(C,D)=\sum_{i=1}^m\sum_{j=1}^n
                \operatorname{ord}_x\bigl(Y_i(s)-Z_j(s)\bigr).
\tag{21.4}
$$

**证明。** 由[第十六章](16_branch_contact_and_noether_intersection.md)的本原参数公式，只用 $C$ 的一列根：将 $D$ 的首一方程代入 $C$ 的本原参数 $t$，其 $t$ 阶就是交数。再令 $t=s^{M/m}$，并在共同变量上把 $D$ 的方程分成线性因子。因取积的阶相加，
$$
I_0(C,D)=\frac{m}{M}\sum_{j=1}^n\operatorname{ord}_s(Y_1-Z_j)
        =m\sum_{j=1}^n\operatorname{ord}_x(Y_1-Z_j).
$$
同时旋转 $s$ 会在 $C$ 的各列上传递，并置换 $D$ 的全部列，阶不变；所以每个 $i$ 的那一行之和相同。乘 $m$ 正好补成双重和。解析交数与这里的形式参数长度也一致：把一支的余式基用于乘另一支方程，有限余核长度由行列式阶给出，完成前后这个阶相同。

由于 $\operatorname{ord}_x(U+V)\ge\min(\operatorname{ord}_x U,\operatorname{ord}_x V)$，任意三列 $A,B,C$ 满足
$$
\operatorname{ord}_x(A-C)\ge\min\bigl(\operatorname{ord}_x(A-B),\operatorname{ord}_x(B-C)\bigr).
$$
所以对固定阈值 $b>0$，接触至少 $b$ 是一种等价关系；提高阈值只能细分这些根簇。这给了另一个计数办法：在每个连续阈值区间内，一个根簇中若有 $u$ 列来自 $C$、$v$ 列来自 $D$，它为当时接触至少为阈值的跨支根对贡献 $uv$。将各区间长度乘以该对数再相加，就是 (21.4)，因为一对接触为 $a$ 的根恰在从零到 $a$ 的阈值范围被计一次。算整个判别式时改用簇中的有序不同根对数。这个计数明确区分「两支有一对很近」和「各对合起来共有多少接触」。

## 习题

<div data-mb-exercise="ch21-ex01">

对 $x=t^4,\ Y(t)=t^6+t^7$，不用多项式判别式矩阵，直接对三种非恒等旋转检查首次相差阶；再求判别式阶和 $\delta$。

</div>

<div data-mb-exercise="ch21-ex02">

对 $x=t^6,\ Y(t)=3t^6+t^9+t^{10}+t^{14}$，计算最大公约数序列、特征指数、判别式阶和 $\delta$。为什么 $3t^6$ 与 $t^{14}$ 都不进入 (21.3)？

</div>

<div data-mb-exercise="ch21-ex03">

取 $C:(t^2,t^3)$ 与 $D:(u^2,u^3+u^5)$。用 (21.4) 给交数；再用单支和跨支的根差求两支合在一起的判别式阶。

</div>

<div data-mb-exercise="ch21-ex04">

证明单支 $Y$ 加入一个阶严格高于最后特征指数的级数，不会改变单支各根接触。另比较在 $x=t^4$ 下 $Y=t^6+t^9$ 与 $Y=t^6+t^7+t^9$ 的 $\delta$。

</div>

<div data-mb-exercise="ch21-ex05">

对 $F=(y^2-x^3)(y-x^2)(y+x^2)$，统一用 $x=s^2$ 写出全部根。按接触阈值的根簇计算判别式阶，并由第十九章求整个曲线的 $\delta$。

</div>

[查看本章题解](SOLUTIONS.md#第二十一章)

## 延伸阅读

[Teissier 关于判别式与奇点不变量的讲义](https://www.math.bgu.ac.il/~kernerdm/eTexts/Teissier_Hunting_of_Invariants_Geometry_of_Discriminant.pdf#page=58) 将特征数据、值半群与跨支交数分别列出；本章只用支集上的单位根作用和已经证明的长度公式，不把这一计算延伸为完整的等奇性分类。
