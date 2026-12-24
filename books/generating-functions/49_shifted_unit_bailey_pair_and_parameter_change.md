# 第四十九章　移位单位 Bailey 对：怎样在不改变第二列时交换参数

上一章的 Bailey 链始终采用参数 $a=1$，所得到的多重和含有整数链各变量的平方，却没有另外的线性项。这解释了 Andrews–Gordon 型乘积中的一个余数选择，但其他余数选择似乎需要新的起点。参数 $a=q$ 会把每一次变换的权重从 $q^{n^2}$ 改成 $q^{n^2+n}$，因而它正好有能力引入所需的线性部分。我们将先证明此参数下的单位 Bailey 对，再找出一个只改第一列、不动第二列的精确参数切换公式。这个公式可以让两种变换先后作用在同一个链上，以便选择由多少个链变量承担线性次数。

## 49.1 两种参数下的有限关系

沿用第 47 章的[Bailey 对定义](47_bailey_pairs_and_finite_limiting_transformation.md)与简记 $(q)_n=(q;q)_n$。对于 $a=1$，定义为
$$
 \beta_n=\sum_{r=0}^n\frac{\alpha_r}{(q)_{n-r}(q)_{n+r}} .
 \tag{49.1}
$$
对于 $a=q$，因 $(q^2;q)_{n+r}=(q)_{n+r+1}/(1-q)$，关系可写为
$$
 \beta_n=\sum_{r=0}^n
       \frac{(1-q)\alpha_r}{(q)_{n-r}(q)_{n+r+1}} .
 \tag{49.2}
$$
这两种形式仅在第二个分母的下标上差一，以及一个常数项为一的因子。前者的有限保持变换为
$$
 \alpha'_n=q^{n^2}\alpha_n,\quad
 \beta'_n=\sum_{j=0}^n\frac{q^{j^2}\beta_j}{(q)_{n-j}},
 \tag{49.3}
$$
后者则为
$$
 \alpha'_n=q^{n^2+n}\alpha_n,\quad
 \beta'_n=\sum_{j=0}^n\frac{q^{j^2+j}\beta_j}{(q)_{n-j}} .
 \tag{49.4}
$$
这两式均已经由第 47 章的一般参数有限变换严格证明。这里不需要为它们另设额外的解析收敛假设。

## 49.2 参数为 $q$ 的单位 Bailey 对

令
$$
 A_n=(-1)^nq^{n(n-1)/2}\frac{1-q^{2n+1}}{1-q}
 \qquad(n\ge0),\qquad B_n=\delta_{n,0}.
 \tag{49.5}
$$
这是实际的有限多项式表达，因为商 $(1-q^{2n+1})/(1-q)=1+q+\cdots+q^{2n}$；特别 $A_0=1$。

**定理。** $(A,B)$ 是相对于 $a=q$ 的 Bailey 对。

**证明。** 对 $n=0$，式 (49.2) 的右边等于 $A_0=1$。对于任意 $n\ge1$，代入 (49.5)，要证明
$$
 \sum_{r=0}^n
 \frac{(-1)^rq^{r(r-1)/2}(1-q^{2r+1})}
             {(q)_{n-r}(q)_{n+r+1}}=0 .
$$
这次分母关于 $r$ 的对称变换不是 $r\mapsto-r$，而是 $r\mapsto-r-1$，因为
$$
 n-(-r-1)=n+r+1,\qquad
 n+(-r-1)+1=n-r .
$$
此外 $(-1)^{-r-1}=-(-1)^r$，且
$$
 \frac{(-r-1)(-r-2)}2=\frac{r(r-1)}2+2r+1.
$$
所以左边可重新写成
$$
 \sum_{r=-n-1}^n\frac{(-1)^rq^{r(r-1)/2}}
                    {(q)_{n-r}(q)_{n+r+1}} .
$$
令 $j=r+n+1$，则 $j=0,\ldots,2n+1$。乘以 $(q)_{2n+1}$，利用有限 $q$-二项式展开，可得
$$
 \begin{aligned}
 &(q)_{2n+1}\sum_{r=-n-1}^n
       \frac{(-1)^rq^{r(r-1)/2}}{(q)_{n-r}(q)_{n+r+1}}\\
 &=(-1)^{n+1}q^{(n+1)(n+2)/2}
   \sum_{j=0}^{2n+1}
    (-1)^j q^{j(j-1)/2}{2n+1\brack j}_q (q^{-n-1})^j\\
 &=(-1)^{n+1}q^{(n+1)(n+2)/2}(q^{-n-1};q)_{2n+1}
 =0 .
 \end{aligned}
$$
最后一个有限乘积的指数范围为 $-n-1,\ldots,n-1$，当 $n\ge1$ 时包含零，故含因子 $1-1$。约去非零的 $(q)_{2n+1}$ 后，得到原命题。证毕。

注意当 $n=0$ 时指数范围仅为 $-1$，不包含零，所以必须另行核对。这正与单位对的第零项为一、其余项为零的规定一致。此证明也显示两种单位对的差异来自两个分母的互换对称：参数一时使用 $r\leftrightarrow-r$，参数 $q$ 时使用 $r\leftrightarrow-r-1$。

## 49.3 保持第二列不变的参数切换

对于相对于 $q$ 的 Bailey 对 $(\alpha,\beta)$，希望不改变 $\beta$，重新表达为相对于 $1$ 的 Bailey 对。为此对每个 $r\ge0$ 定义
$$
 C_r=\frac{1-q}{1-q^{2r+1}},\qquad
 D_r=-q^{2r+1}C_r .
$$

**定理（参数降一的有限切换）。** 设 $(\alpha,\beta)$ 是相对于 $q$ 的 Bailey 对。令
$$
 \boxed{\widetilde\alpha_0=\alpha_0,\qquad
 \widetilde\alpha_r=C_r\alpha_r+D_{r-1}\alpha_{r-1}
 \quad(r\ge1).}
 \tag{49.6}
$$
则 $(\widetilde\alpha,\beta)$ 是相对于 $1$ 的 Bailey 对。

**证明。** 对 $0\le r\le n$，有核恒等式
$$
 \begin{aligned}
 \frac{1-q}{(q)_{n-r}(q)_{n+r+1}}
 &=\frac{C_r}{(q)_{n-r}(q)_{n+r}}\\
 &\quad+\mathbf1_{\{r<n\}}\frac{D_r}{(q)_{n-r-1}(q)_{n+r+1}},
 \end{aligned}
 \tag{49.7}
$$
其中第二项只在 $r<n$ 时写入，避免引入负下标。确实，若 $r<n$，右边通分到左边的分母后，其分子为
$$
 C_r(1-q^{n+r+1})+D_r(1-q^{n-r})
 =C_r(1-q^{2r+1})=1-q .
$$
中间含有 $q^n$ 的部分消去，是因为 $D_r=-q^{2r+1}C_r$。如果 $r=n$，第二项本来不存在，但通分时对应因子 $1-q^{n-r}$ 恰为零，而第一项通分后分子仍是 $C_r(1-q^{2r+1})=1-q$。因此边界情形也满足 (49.7)。

将 (49.7) 乘以 $\alpha_r$ 后，对 $r=0,\ldots,n$ 求和，并在第二项中令 $s=r+1$，得到
$$
 \begin{aligned}
 \beta_n&=\sum_{r=0}^n\frac{C_r\alpha_r}{(q)_{n-r}(q)_{n+r}}
     +\sum_{s=1}^n\frac{D_{s-1}\alpha_{s-1}}
                         {(q)_{n-s}(q)_{n+s}}\\
 &=\sum_{r=0}^n\frac{\widetilde\alpha_r}{(q)_{n-r}(q)_{n+r}}.
 \end{aligned}
$$
因为 $C_0=1$，第一项中 $r=0$ 正好取 $\widetilde\alpha_0=\alpha_0$。最后一个式子就是参数一的 Bailey 关系。证毕。

该变换保持整个第二列逐项不动，而对第一列只依赖相邻两个指标，且所有分母 $1-q^{2r+1}$ 在形式级数环中是单元。如果原 $\alpha_r$ 都是无负幂的形式级数，那么 $\widetilde\alpha_r$ 也保持这一性质。这将在无穷极限中很有用。

## 49.4 对移位链应用参数切换

从单位对 $(A,B)$ 开始，连续应用参数为 $q$ 的变换 (49.4) 共 $s\ge1$ 次，所得第一列为
$$
 A^{[s]}_n=q^{s(n^2+n)}A_n .
$$
所得第二列记为 $B^{[s]}$。因初始 $B_n=\delta_{n,0}$，第一次变换无论参数是一还是 $q$，新第二列都恰为 $1/(q)_n$；进一步变换才开始给内部指标添加平方及线性权重。

对 $(A^{[s]},B^{[s]})$ 施行 (49.6)，保持第二列不变，将第一列变为 $\gamma^{[s]}$。对 $n\ge1$，依公式直接计算
$$
 C_n A^{[s]}_n
  =(-1)^nq^{s(n^2+n)+n(n-1)/2},
$$
以及
$$
 \begin{aligned}
 D_{n-1} A^{[s]}_{n-1}
 &=(-1)^n q^{2n-1+s(n^2-n)+(n-1)(n-2)/2}\\
 &=(-1)^n q^{s(n^2-n)+n(n+1)/2}.
 \end{aligned}
$$
因此
$$
 \boxed{\gamma^{[s]}_0=1,\qquad
 \gamma^{[s]}_n=(-1)^n\left(
 q^{s(n^2+n)+n(n-1)/2}
 +q^{s(n^2-n)+n(n+1)/2}\right)\ (n\ge1).}
 \tag{49.8}
$$
这是相对于参数一的 Bailey 对的第一列。它把两个互相对称的二次式加在一起：若进一步乘以 $q^{\ell n^2}$，正、负的线性项将在双边求和中自然合并。下一章将据此选择 $s$ 的大小，得到模数不变而被排除余数可以改变的全部分析型 Andrews–Gordon 恒等式。

## 习题

<div data-mb-exercise="ch49-ex01">

直接核对单位移位 Bailey 对 $(A,B)$ 在 $n=0,1$ 时的关系，求 $A_1$ 并验证 $B_1=0$。

</div>

<div data-mb-exercise="ch49-ex02">

在核切换公式 (49.7) 中取 $n=1,r=0$，通过通分验证两个项之和。同时说明当 $r=n=1$ 时为何第二项必须省略且第一项仍有效。

</div>

<div data-mb-exercise="ch49-ex03">

假设相对于 $q$ 的 Bailey 对具有第一列 $\alpha_0,\alpha_1,\alpha_2$。利用 (49.6) 显式写出切换后的 $\widetilde\alpha_0,\widetilde\alpha_1,\widetilde\alpha_2$。

</div>

<div data-mb-exercise="ch49-ex04">

对 $s=1$，化简式 (49.8)，证明它恰为将第 47 章的参数一单位对施行一次参数一变换后的第一列，并解释两者的第二列也相同。

</div>

<div data-mb-exercise="ch49-ex05">

对移位单位对连续应用两次参数 $q$ 的变换，求所得 $\beta_0,\beta_1,\beta_2$，并计算切换后的第一项 $\gamma^{[2]}_1$。

</div>
