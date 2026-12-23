# 第十八章　正积分与公共分母：一族对数的无理性

上一章先制造整数，再证明它接近零。要研究 \(\log2\)，没有必要逐项追踪它的小数或直接放大某个缓慢收敛的级数。取一个在区间两端都消失、在内部为正的有理函数，把它的幂积分出来：这个值既随幂次迅速变小，又只含一个对数和一个有理项。真正需要过关的是有理项的分母；如果只是粗略乘一个阶乘，就可能把已经很小的积分重新放大。本章用二项式系数控制所需的公共分母，并把这个方法推广到相邻整数的比。

## 18.1 公共分母的指数上界

记 \(D_n=\operatorname{lcm}(1,2,\ldots,n)\)，其中 \(n\ge1\)。上一章的阶乘总能消去这些分母，但此处需要增长更缓的 \(D_n\)。

**引理。** 对所有 \(n\ge1\)，\(D_n\le4^n\)。

**证明。** 写 \(n=k+\ell\)，其中 \(k=\lfloor n/2\rfloor,\ \ell=\lceil n/2\rceil\)。由第八章的阶乘取整公式，对每个素数 \(p\)，
\[
 v_p\binom nk=\sum_{h\ge1}
       \left(\left\lfloor\frac{n}{p^h}\right\rfloor
           -\left\lfloor\frac{k}{p^h}\right\rfloor
           -\left\lfloor\frac{\ell}{p^h}\right\rfloor\right).
\]
各项非负，且 \(\ell<p^h\le n\) 时相应项为 \(1\)。而 \(v_p(D_n)-v_p(D_\ell)\) 正是满足该区间条件的 \(h\) 的个数。故 \(D_n\mid D_\ell\binom nk\)。现在归纳：\(D_1=1\)；若 \(n=2k\)，用 \(\binom{2k}{k}\le 4^k\) 得 \(D_n\le4^k 4^k\)。若 \(n=2k+1\ge3\)，二项式和 \(2^{2k+1}\) 中有两个相等的中央项，故 \(\binom{2k+1}{k}\le4^k\)。于是 \(D_n\le4^{k+1}4^k=4^n\)，归纳完成。

## 18.2 同一个积分读出小量和整数系数

固定整数 \(1\le a<b\)，令 \(L=\log(b/a)>0\)，对 \(n\ge1\) 定义
\[
 I_n=\int_a^b\left(\frac{(x-a)(b-x)}{x}\right)^n\frac{dx}{x}.
\]
其内部括号等于 \(a+b-x-ab/x\)。由 \(x+ab/x\ge2\sqrt{ab}\)，且几何平均数 \(\sqrt{ab}\) 在区间内，括号的最大值正是 \(M=(\sqrt b-\sqrt a)^2>0\)。因此
\[
 0<I_n\le L M^n .
\]
接下来把同一个 \(I_n\) 写成线性形式。

**引理。** 存在 \(C_n\in\mathbb Z_{>0}\) 与 \(R_n\in\mathbb Q\) 使 \(I_n=C_n L+R_n\) 且 \(D_n R_n\in\mathbb Z\)。具体地，
\[
 C_n=\sum_{h=0}^{n}\binom nh^2 a^{n-h}b^h .
\]

**证明。** 写 \((x-a)^n(b-x)^n=\sum_{j=0}^{2n}p_jx^j\)，\(p_j\in\mathbb Z\)。逐项将 \(p_jx^{j-n-1}\) 从 \(a\) 积到 \(b\)。当 \(j=n\)，积分等于 \(p_n L\)。为取出 \(p_n\)，在第一因子中选 \(x^h\)，在第二因子中选 \(x^{n-h}\)，两处负号的次数相同，故贡献 \(\binom nh^2a^{n-h}b^h\)，得到所示的正系数。

当 \(j>n\)，令 \(u=j-n\in\{1,\ldots,n\}\)，这项是 \(p_j(b^u-a^u)/u\)，乘 \(D_n\) 后为整数。当 \(j<n\)，令 \(u=n-j\in\{1,\ldots,n\}\)，该项为 \(p_j(a^{-u}-b^{-u})/u\)。此处看似还会出现 \(a^u b^u\) 的分母，其实已在分子中：任一对指数 \(h,s\) 满足 \(h+s=j\) 时，对 \(p_j\) 的贡献含 \(a^{n-h}b^{n-s}\)，而 \(n-h,n-s\ge n-j=u\)，所以 \((ab)^u\mid p_j\)。于是 \(p_j(a^{-u}-b^{-u})/u\) 也只需用 \(D_n\) 清分母。把除 \(j=n\) 外的项相加即证。

## 18.3 分母与积分相乘仍趋于零

**定理。** 若 \(1\le a<b\) 为整数且 \(4(\sqrt b-\sqrt a)^2<1\)，则 \(\log(b/a)\) 为无理数。特别地对每个整数 \(a\ge1\)，\(\log((a+1)/a)\) 为无理数。

**证明。** 令整数 \(A_n=D_nC_n>0,\ B_n=-D_nR_n\)。由两种计算，
\[
 0<A_nL-B_n=D_nI_n\le L(4M)^n\longrightarrow0 .
\]
第十七章的非零线性形式判据遂证明 \(L\) 无理。若 \(b=a+1\)，则
\[
 M=(\sqrt{a+1}+\sqrt a)^{-2}\le(\sqrt2+1)^{-2}<1/4
\]
正好满足条件。取 \(a=1,b=2\) 就得到 \(\log2\) 无理。

这些线性形式同时给出有理数 \(B_n/A_n<L\)；其与 \(L\) 的差实际是 \(I_n/C_n\)，而证明无理性时估计的是乘回 \(A_n\) 的差。条件 \(4M<1\) 是当前积分加上初等分母界给出的充分条件，不是对数无理性的必要条件。关于积分构造的进一步应用，可读 Brisebarre 等人的[对数无理性估计论文](https://algo.inria.fr/seminars/sem01-02/brisebarre.pdf)。

## 习题

<div data-mb-exercise="ch18-ex01">

算 \(D_2,D_3,D_5\)，核对 \(n=5\) 时的整除式 \(D_n\mid D_{\lceil n/2\rceil}\binom n{\lfloor n/2\rfloor}\)。说明把 \(\lceil n/2\rceil\) 换成 \(\lfloor n/2\rfloor\) 后何处就错了。

</div>

<div data-mb-exercise="ch18-ex02">

对 \(a=1,b=2\)，不要使用通项的 \(R_n\)，直接算 \(I_1,I_2\)，给出由它们得到的两个 \(\log2\) 的有理下界。

</div>

<div data-mb-exercise="ch18-ex03">

验证 \((a,b)=(5,7)\) 满足条件，故尽管不相邻，也能证明 \(\log(7/5)\) 无理。若把两个端点同时乘整数 \(c>0\)，\(b/a\) 不变，为什么这一充分条件却可能失效？

</div>

<div data-mb-exercise="ch18-ex04">

证明 \(\lim_{n\to\infty}I_n^{1/n}=M\)，从而区分积分本身精确的指数衰减（当 \(M<1\) 时）与乘 \(D_n\) 后使用的上界。

</div>

<div data-mb-exercise="ch18-ex05">

用 Cauchy–Schwarz 夹住 \(C_n\)，求 \(\lim_{n\to\infty}C_n^{1/n}\)，并结合第 4 题给出有理下逼近误差的 \(n\) 次方根极限。

</div>

[查看本章题解](SOLUTIONS.md#第十八章)
