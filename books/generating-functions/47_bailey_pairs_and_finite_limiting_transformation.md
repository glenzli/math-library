# 第四十七章　Bailey 对与有限三角变换：一个求和恒等式怎样产生新的恒等式

前面从有限 Gauss 多项式和 Jacobi 三重积推导了 Rogers–Ramanujan 乘积，得到两条十分特殊的分拆恒等式。如果目标不再是证明某个孤立恒等式，而是从已知的恒等式有组织地生成另一个恒等式，就需要识别一个可重复使用的代数结构。Bailey 对将两列级数之间的关系写成一个下三角线性变换；合适的二次指数加权与一次新的有限卷积能够保持这种关系。我们在本章中从有限 $q$-二项式展开严格证明这种变换，再构造一个最基本的初始对。下一章将迭代这一变换，把单重求和扩展为任意有限重数的求和，并读出一族新的奇模乘积恒等式。

## 47.1 有限乘积和 Bailey 对

采用前文的记号
$$
 (z;q)_n=\prod_{i=0}^{n-1}(1-zq^i),\quad
 (z;q)_0=1,\quad (q)_n=(q;q)_n .
$$
对 $0\le k\le n$ 令
$$
 {n\brack k}_q=\frac{(q)_n}{(q)_k(q)_{n-k}},
$$
超出这个范围的下标按零处理。以下先在有理函数域 $\mathbb Q(a,q)$ 内作有限恒等式运算，因而分母都是非零元素；当特殊化 $a=q^c$、$c\ge0$ 时，它们也均是常数项为一的形式幂级数单元。这样区分形式有限运算和下一章的无穷级数极限，可避免误用收敛性。

若两列有理函数 $(\alpha_n)_{n\ge0},(\beta_n)_{n\ge0}$ 满足
$$
 \boxed{\beta_n=\sum_{r=0}^{n}
 \frac{\alpha_r}{(q)_{n-r}(aq;q)_{n+r}},}
 \tag{47.1}
$$
则称 $(\alpha,\beta)$ 是相对于参数 $a$ 的 **Bailey 对**。取 $n=0$ 便知 $\beta_0=\alpha_0$。这是一个下三角变换，且对角系数 $1/(aq;q)_{2n}$ 非零，所以任意给定全部 $\alpha_n$ 可唯一计算 $\beta_n$，反之，逐个解出 $\alpha_n$ 也得到唯一逆变换：第 $n$ 步只需把已经知道的 $r<n$ 的贡献从 $\beta_n$ 中减去，再乘 $(aq;q)_{2n}$。我们只用这一有限三角关系，不预设更复杂的解析求和公式。

## 47.2 一个带自由参数的有限恒等式

先证明用于变换的核心。对整数 $m\ge0$，以及自由参数 $b$，有
$$
 \boxed{\sum_{k=0}^m
 {m\brack k}_q b^k q^{k^2}(bq^{k+1};q)_{m-k}=1.}
 \tag{47.2}
$$
等价地，将两侧除以 $(q)_m(bq;q)_m$，得
$$
 \sum_{k=0}^m
 \frac{b^kq^{k^2}}{(q)_{m-k}(q)_k(bq;q)_k}
 =\frac1{(q)_m(bq;q)_m}.
 \tag{47.3}
$$
等价性使用乘积拆分 $(bq;q)_m=(bq;q)_k(bq^{k+1};q)_{m-k}$。

**证明。** 利用第十三章的[有限 $q$-二项式展开](13_q_binomial_and_rectangular_partitions.md)所给出的恒等式
$$
 (x;q)_s=\sum_{j=0}^{s}(-1)^j q^{j(j-1)/2}{s\brack j}_q x^j.
$$
这个展开也可以直接由乘积递推证明：从 $s=0$ 开始，追加因子 $1-xq^s$ 后比较 $x^j$ 系数，得到 Gauss 递推
$$
 {s+1\brack j}_q={s\brack j}_q+q^{s+1-j}{s\brack j-1}_q,
$$
而这条递推可由阶乘比通分直接核对。

将展开用于 (47.2) 左边的 $(bq^{k+1};q)_{m-k}$。固定 $0\le\ell\le m$，要取 $b^\ell$ 项，须令展开指标 $j=\ell-k$，于是系数为
$$
 \sum_{k=0}^{\ell}
 {m\brack k}_q{m-k\brack\ell-k}_q
 (-1)^{\ell-k}q^{k^2+(k+1)(\ell-k)+(\ell-k)(\ell-k-1)/2}.
$$
由阶乘比直接消去公共因子，
$$
 {m\brack k}_q{m-k\brack\ell-k}_q
 ={m\brack\ell}_q{\ell\brack k}_q.
$$
同时指数满足
$$
 k^2+(k+1)(\ell-k)+\frac{(\ell-k)(\ell-k-1)}2
 =\frac{\ell(\ell+1)}2+\frac{k(k-1)}2 .
$$
因此所求系数等于
$$
 (-1)^\ell {m\brack\ell}_q q^{\ell(\ell+1)/2}
 \sum_{k=0}^{\ell}(-1)^kq^{k(k-1)/2}{\ell\brack k}_q
 =(-1)^\ell {m\brack\ell}_q q^{\ell(\ell+1)/2}(1;q)_\ell .
$$
当 $\ell=0$ 时该式为一；当 $\ell\ge1$ 时，$(1;q)_\ell$ 含因子 $1-1=0$，故系数为零。于是左边是常数多项式一，证明完成。

这条恒等式的特别之处不在于某一个参数的取值，而在于它对所有自由参数 $b$ 都成立。因此后面可以把 $b$ 换成与内部求和指标有关的 $aq^{2r}$，仍然保持精确性。

## 47.3 Bailey 对保持的变换

**定理（Bailey 变换的极限型有限形式）。** 若 $(\alpha,\beta)$ 是相对于 $a$ 的 Bailey 对，定义
$$
 \alpha'_n=a^nq^{n^2}\alpha_n,\qquad
 \beta'_n=\sum_{j=0}^n \frac{a^jq^{j^2}\beta_j}{(q)_{n-j}} .
 \tag{47.4}
$$
则 $(\alpha',\beta')$ 仍是相对于同一个 $a$ 的 Bailey 对。

**证明。** 将原 Bailey 关系代入新 $\beta'_n$，得到
$$
 \begin{aligned}
 \beta'_n
 &=\sum_{j=0}^n\frac{a^jq^{j^2}}{(q)_{n-j}}
       \sum_{r=0}^j
       \frac{\alpha_r}{(q)_{j-r}(aq;q)_{j+r}}\\
 &=\sum_{r=0}^n\alpha_r
       \sum_{j=r}^n
       \frac{a^jq^{j^2}}
       {(q)_{n-j}(q)_{j-r}(aq;q)_{j+r}}.
 \end{aligned}
$$
所有和有限，故可以直接交换顺序。固定 $r$，设 $k=j-r$、$m=n-r$、$b=aq^{2r}$。注意
$$
 a^jq^{j^2}=a^rq^{r^2}b^kq^{k^2},\qquad
 (aq;q)_{j+r}=(aq;q)_{2r}(bq;q)_k .
$$
于是内部求和等于
$$
 \frac{a^rq^{r^2}}{(aq;q)_{2r}}
 \sum_{k=0}^m
 \frac{b^kq^{k^2}}{(q)_{m-k}(q)_k(bq;q)_k}.
$$
由式 (47.3)，该式化为
$$
 \frac{a^rq^{r^2}}{(aq;q)_{2r}(q)_{n-r}(bq;q)_{n-r}}
 =\frac{a^rq^{r^2}}{(q)_{n-r}(aq;q)_{n+r}}.
$$
代回外层求和即得
$$
 \beta'_n=\sum_{r=0}^n
       \frac{\alpha'_r}{(q)_{n-r}(aq;q)_{n+r}},
$$
这正是 Bailey 对的定义。证毕。

这个变换被称作通常 Bailey 引理的一种极限型形式，但本节证明的是完整的有限恒等式，完全没有把上限 $n$ 放到无穷远。它的重要性质是能反复使用而不改变参数 $a$，这将产生 Bailey 链。

## 47.4 一个显式的单位 Bailey 对

接下来特殊化为 $a=1$。定义
$$
 \alpha_0=1,\qquad
 \alpha_n=(-1)^nq^{n(n-1)/2}(1+q^n)\quad(n\ge1),
 \qquad
 \beta_n=\begin{cases}1,&n=0,\\0,&n\ge1.\end{cases}
 \tag{47.5}
$$

**命题。** 上述 $(\alpha,\beta)$ 是相对于 $a=1$ 的 Bailey 对。

**证明。** 对 $n=0$，Bailey 关系显然成立。若 $n\ge1$，分母 $(aq;q)_{n+r}$ 变成 $(q)_{n+r}$。利用 $r$ 与 $-r$ 的对称性，
$$
 \begin{aligned}
 \sum_{r=0}^{n}\frac{\alpha_r}{(q)_{n-r}(q)_{n+r}}
 &=\sum_{r=-n}^{n}
     \frac{(-1)^r q^{r(r-1)/2}}
          {(q)_{n-r}(q)_{n+r}}.
 \end{aligned}
$$
确实，对于正 $r$，负下标 $-r$ 的同一分母产生的指数为 $r(r+1)/2$，与正下标项相加正好得到 $(-1)^r q^{r(r-1)/2}(1+q^r)$；零项只出现一次。

令 $j=r+n$，并将阶乘比分母写成 Gauss 二项式，得到
$$
 \begin{aligned}
 &(q)_{2n}\sum_{r=-n}^{n}
     \frac{(-1)^r q^{r(r-1)/2}}
          {(q)_{n-r}(q)_{n+r}}\\
 &=(-1)^n q^{n(n+1)/2}
 \sum_{j=0}^{2n}(-1)^j q^{j(j-1)/2}
           {2n\brack j}_q (q^{-n})^j\\
 &=(-1)^n q^{n(n+1)/2}(q^{-n};q)_{2n}=0 .
 \end{aligned}
$$
最后等号是因为有限乘积中从指数 $-n$ 到 $n-1$ 的因子包括 $1-q^0=0$。这里有限展开临时使用了负幂 $q^{-n}$，作为有理函数运算完全合法；原来的双边和中各基准指数并不为负。于是 $n\ge1$ 时左边为零，与 $\beta_n$ 一致。证毕。

将式 (47.4) 用于这个单位对一次，$a=1$ 时新对为
$$
 \alpha'_n=q^{n^2}\alpha_n,\qquad
 \beta'_n=\frac1{(q)_n},
$$
因为在 $\beta'_n$ 的求和中只有 $j=0$ 的项非零。这给出一个显式、非平凡的新 Bailey 对。下一章将从这个初始对继续迭代并求它的无穷和。

## 习题

<div data-mb-exercise="ch47-ex01">

对 $m=1$ 与 $m=2$ 将式 (47.2) 左边展开成关于 $b$ 的多项式，直接核对恒等式。

</div>

<div data-mb-exercise="ch47-ex02">

给定相对于 $a$ 的 Bailey 对，写出 $n=1$ 时原关系，并通过代数运算解出 $\alpha_1$，用 $\beta_0,\beta_1$ 表示。

</div>

<div data-mb-exercise="ch47-ex03">

在 Bailey 变换证明的内部求和中取 $n=2,r=1$，直接核对两项之和等于 $aq/((q)_1(aq;q)_3)$。

</div>

<div data-mb-exercise="ch47-ex04">

检查单位 Bailey 对在 $n=1$ 与 $n=2$ 时均满足 $\beta_n=0$。对 $n=2$ 可使用有限 $q$-二项式乘积而不必把分母全部展开。

</div>

<div data-mb-exercise="ch47-ex05">

对单位 Bailey 对连续应用式 (47.4) 两次（$a=1$）。求 $\alpha^{(2)}_n$ 的表达式，以及 $\beta^{(2)}_0,\beta^{(2)}_1,\beta^{(2)}_2$。

</div>
