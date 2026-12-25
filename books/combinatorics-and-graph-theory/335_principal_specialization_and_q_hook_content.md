# 第三百三十五章　Schur 函数的主特化与 q-钩含量公式：怎样同时记录半标准表的格数权重而不逐张枚举？

通常的钩含量公式把变量全部置一，数出可以用有限字母表填充的半标准 Young 表总数。若将变量改为 $1,q,q^2,\ldots$，每种字母带有不同的几何级数权重，就能得到更细致的生成函数。双交替行列式经几何级数特化后仍可逐项约简，关键是每一行的钩长其实可以从一段整数中删去若干由行长度差确定的数得到。本章证明 q-钩含量公式，并从有限字母表严格过渡到无限主特化。

## 335.1 主特化记录字母指标总和

设 $\lambda=(\lambda_1,\lambda_2,\ldots)$ 为有限划分，取 $m\ge\ell(\lambda)$。给定半标准表 $T$，每种字母 $a\in\{1,\ldots,m\}$ 赋权 $q^{a-1}$，则
$$
 S_{\lambda,m}(q)=s_\lambda(1,q,\ldots,q^{m-1})
 =\sum_T q^{\sum_{c\in\lambda}(T(c)-1)}.
 \tag{335.1}
$$
这个定义使用[第 152 章的半标准表 Schur 函数](152_semistandard_tableaux_schur_and_jacobi_trudi.md)，因此 $S_{\lambda,m}$ 本身就是非负整数系数多项式。

记
$$
 b(\lambda)=\sum_{i\ge1}(i-1)\lambda_i.
$$
普通 Young 图形中的任何格只要位于第 $i$ 行，其同列上方必有 $i-1$ 个格；列严格递增且最小字母为一，故该格至少填 $i$。每格都取行号得到一张合法半标准表，而且是唯一使全部格达到其最小字母值的表。因此 $S_{\lambda,m}$ 的最低次幂恰为 $q^{b(\lambda)}$，该项系数为一。

## 335.2 从交替行列式得到第一种乘积

将形状补零至 $m$ 行，写
$$
 \beta_i=\lambda_i+m-i,\qquad \delta_i=m-i
 \qquad(1\le i\le m).
$$
两组数均严格递减且非负，称 $\beta_i$ 为补足后的 $\beta$ 数。由[第 153 章双交替行列式](153_schur_bialternants_and_hook_content.md)，把有限字母表 $X$ 取为 $x_j=q^{j-1}$ 可得
$$
 S_{\lambda,m}(q)
 =\frac{\det\big((q^{\beta_i})^{j-1}\big)_{i,j}}
        {\det\big((q^{\delta_i})^{j-1}\big)_{i,j}}
 =\prod_{i<j}\frac{q^{\beta_j}-q^{\beta_i}}
                         {q^{\delta_j}-q^{\delta_i}}.
$$
这里在有理函数域 $\mathbb Q(q)$ 中计算，使用 Vandermonde 公式，$q$ 是形式变量，因此相关分母均不是零多项式。对每个因子提取较小指数的幂 $q^{\beta_j},q^{\delta_j}$，得到
$$
 S_{\lambda,m}(q)=
 q^{b(\lambda)}
 \prod_{1\le i<j\le m}
 \frac{1-q^{\beta_i-\beta_j}}{1-q^{j-i}}.
 \tag{335.2}
$$
因为提取的总指数为 $\sum_{i<j}(\beta_j-\delta_j)=\sum_j(j-1)\lambda_j=b(\lambda)$。这已是有限主特化的乘积公式，但其因子与每对行相关，下一步将它改写成每个格一个因子。

## 335.3 一行中的钩长是从整数区间删出若干点

令 $\lambda'$ 为共轭划分，格 $(i,j)$ 的钩长按第 149 章的约定为
$$
 h_{ij}=\lambda_i-j+\lambda'_j-i+1.
$$
它等于该格右方格数加下方格数再加自己。

**引理（逐行钩长多重集）。** 对每个 $1\le i\le m$，第 $i$ 行的所有钩长恰为
$$
 \{1,2,\ldots,\beta_i\}\setminus
       \{\beta_i-\beta_j:i<j\le m\}.
 \tag{335.3}
$$
其中空行也允许，左右都作为普通集合理解（因为同一行的钩长互异）。

**证明。** 对本行第 $t$ 列的格（$1\le t\le\lambda_i$），有
$$
 \beta_i-h_{it}=t-1+m-\lambda'_t=:g_t.
$$
这些 $g_t$ 随 $t$ 严格递增，因为 $\lambda'_t$ 非增。它们均介于零与 $\beta_i-1$ 之间：$m\ge\lambda'_t$ 给下界，而 $h_{it}\ge1$ 给上界。因此这一行的 $\lambda_i$ 个钩长都是在 $1,\ldots,\beta_i$ 中的互异整数。

对于任意 $j>i$，数 $\beta_j$ 也在 $0,\ldots,\beta_i-1$ 范围内，且彼此互异。我们断言没有一个 $\beta_j$ 能等于 $g_t$。反设
$$
 \lambda_j+m-j=t-1+m-\lambda'_t,
$$
则等价于 $\lambda_j-t+1=j-\lambda'_t$。若 $j\le\lambda'_t$，说明第 $j$ 行至少含列 $t$，故 $\lambda_j\ge t$，左侧至少一、右侧至多零，矛盾。若 $j>\lambda'_t$，则第 $j$ 行不含列 $t$，故 $\lambda_j<t$，左侧至多零、右侧至少一，也矛盾。因此两组数 $g_t$ 与 $\beta_j$（$j>i$）没有交集。

两组数的总数量为 $\lambda_i+(m-i)=\beta_i$，正好填满 $0,\ldots,\beta_i-1$。用映射 $v\mapsto\beta_i-v$ 将这一区间变为 $1,\ldots,\beta_i$，即可得式 (335.3)。当 $\lambda_i=0$ 时第一组为空，第二组已占全部区间，故结果也有效。证毕。

例如 $\lambda=(3,2)$ 补足到 $m=3$ 行，$\beta=(5,3,0)$。第一行的删去值为 $5-3=2,5-0=5$，故三个钩长为 $1,3,4$。第二行只删去 $3-0=3$，所以钩长为一、二，与逐格计算完全一致。

## 335.4 q-钩含量公式

记有限 q 阶乘
$$
 (q;q)_a=\prod_{k=1}^a(1-q^k),\qquad (q;q)_0=1.
$$
由式 (335.3)，逐行相乘得到
$$
 \prod_{(i,j)\in\lambda}(1-q^{h_{ij}})
 =\frac{\prod_{i=1}^m(q;q)_{\beta_i}}
        {\prod_{1\le i<j\le m}(1-q^{\beta_i-\beta_j})}.
 \tag{335.4}
$$
定义格 $(i,j)$ 的含量为 $j-i$。其与 $m$ 相加均为正整数，因为每格的 $i\le m,j\ge1$。逐行有
$$
 \prod_{j=1}^{\lambda_i}(1-q^{m+j-i})
 =\frac{(q;q)_{\beta_i}}{(q;q)_{m-i}}.
$$
另一方面，$\prod_{i<j}(1-q^{j-i})=\prod_i(q;q)_{m-i}$（两边每个距离 $k$ 的因子重数均为 $m-k$）。将这些关系代入式 (335.2)，得到

**定理（q-钩含量公式）。**
$$
 s_\lambda(1,q,\ldots,q^{m-1})
 =q^{b(\lambda)}
   \prod_{(i,j)\in\lambda}
   \frac{1-q^{m+j-i}}{1-q^{h_{ij}}}.
 \tag{335.5}
$$

式子在有理函数形式下写出，但已经由半标准表定义证明整个表达式等于一个多项式；不能因为它有分母，就把它误解为仅在避开分母零点时成立的数值公式。

令 $q\to1$，每个因子 $\frac{1-q^a}{1-q^h}$ 趋于 $a/h$，且 $q^{b(\lambda)}\to1$，最终恢复式 (153.3) 的普通钩含量公式。相比通常公式，(335.5) 进一步知道表的字母指标总和的整个分布。

例如形状 $(2,1)$ 用三个字母时，$b=1$，三个格的钩长为三、一、一，含量为零、一、负一。式 (335.5) 给
$$
 S_{(2,1),3}(q)
 =q\frac{(1-q^3)(1-q^4)(1-q^2)}{(1-q^3)(1-q)^2}
 =q+2q^2+2q^3+2q^4+q^5.
$$
将 $q=1$ 代入得到八张半标准表，与普通钩含量公式一致。

## 335.5 无限主特化与有限多项式的互反性

固定 $\lambda$ 后允许字母表无限增加。对任一指数上限 $D$，若 $T$ 中有字母 $a>D+1$，则单该格已使权重指数至少为 $D+1$，不可能贡献次数不超过 $D$ 的项。因此当 $m>D+1$ 时，有限主特化的这些系数已稳定。我们可在形式幂级数环 $\mathbb Z[[q]]$ 中定义
$$
 s_\lambda(1,q,q^2,\ldots)
 =\lim_{m\to\infty}s_\lambda(1,q,\ldots,q^{m-1})
$$
的逐系数极限。对每个格，$1-q^{m+j-i}$ 随 $m$ 增大逐系数趋向一，而 $1-q^{h_{ij}}$ 有常数项一，故在形式幂级数环中可逆。由式 (335.5) 得
$$
 s_\lambda(1,q,q^2,\ldots)
 =\frac{q^{b(\lambda)}}{\prod_{c\in\lambda}(1-q^{h(c)})}.
 \tag{335.6}
$$
下一章将把它解释为标准 Young 表主指标生成多项式与一个简单阶乘因子的乘积。

在有限 $m$ 时，变量顺序反转及齐次性还有另一个有用结论。若 $n=|\lambda|$，则
$$
 q^{(m-1)n}S_{\lambda,m}(q^{-1})
 =s_\lambda(q^{m-1},q^{m-2},\ldots,1)
 =S_{\lambda,m}(q).
 \tag{335.7}
$$
最后一步来自 Schur 函数对称性。已知最低次为 $b(\lambda)$、最低次系数为一，则最高次为 $(m-1)n-b(\lambda)$ 且系数也是一；每个权重指数 $j$ 的系数与指数 $(m-1)n-j$ 的系数相等。该结论只比较有限主特化多项式，不能把无限形式幂级数误当成同样的有限互反多项式。

## 习题

<div data-mb-exercise="ch335-ex01">

对 $\lambda=(3,2)$ 补足到 $m=3$ 行，计算三个 $\beta$ 数以及各行用式 (335.3) 得到的钩长集合。再用逐格钩长定义核对。

</div>

<div data-mb-exercise="ch335-ex02">

用 q-钩含量公式求 $s_{(2,2)}(1,q,q^2)$，展开成多项式，并核对 $q=1$ 时的半标准表数。

</div>

<div data-mb-exercise="ch335-ex03">

对单列形状 $(1^r)$、$m\ge r$，将式 (335.5) 化为 $q^{r(r-1)/2}\begin{bmatrix}m\\r\end{bmatrix}_q$，其中 q-二项系数用有限 q 阶乘之商定义。解释最低权重的表为何唯一。

</div>

<div data-mb-exercise="ch335-ex04">

求无限主特化 $s_{(2,1)}(1,q,q^2,\ldots)$ 的有理形式，并展开到 $q^4$ 次项（更高次忽略）。

</div>

<div data-mb-exercise="ch335-ex05">

对于 $\lambda=(3,2)$、$m=4$，不展开全部多项式，求 $S_{\lambda,m}$ 的最低次数与最高次数、相应系数，并写出式 (335.7) 的系数对称关系。

</div>
