# 第一百一十九章　等差数列中的加权调和和：怎样保留线性主项以外的常数

上一章的轮廓积分不仅推出了等差类素数计数的渐近主项，还得到一个反常积分收敛的结论。若把素数幂的权从 $\log p$ 改为 $\log p/p^k$，这个收敛的积分就精确决定了对数主项后面的常数。然后再用一次分部求和，可以从对数权下降到普通素数倒数，得到固定等差类的 Mertens 常数。

## 119.1 从 Tauberian 积分取出有限常数

仍固定 $q\ge2$、$\gcd(a,q)=1$。写 $h=\varphi(q)$、$c=1/h$，并记 $A(x)=\psi_{q,a}(x)$，沿用第 118.3 节的带 Mangoldt 权的计数函数。由命题 117.2，$D_{q,a}(s)$ 在 $s=1$ 的主部为 $c/(s-1)$，定义其常数项
$$
 d_{q,a}=\lim_{s\to1}\left(D_{q,a}(s)-\frac c{s-1}\right).
$$
这是复平面邻域中全纯函数在一处的值，极限存在且为实数，因为 $D_{q,a}$ 在充分靠右的实轴上是实值。由 (118.3) 的去极点表达，上一章 Laplace 变换延拓到零处的值等于 $d_{q,a}-c$。结合定理 118.1，
$$
 \lim_{x\to\infty}\int_1^x\frac{A(u)-cu}{u^2}\,\mathrm du=d_{q,a}-c .
 \tag{119.1}
$$
这是在上一章的反常积分里换元 $u=e^t$ 得到的。积分一般只由该定理保证反常收敛；此处不假设绝对收敛。

**命题 119.1。** 当 $x\to\infty$ 时，
$$
 \sum_{\substack{n\le x\\n\equiv a\ (q)}}\frac{\Lambda(n)}n
     = c\log x+d_{q,a}+o(1).
 \tag{119.2}
$$

**证明。** 对每个 $n\le x$，$1/n=1/x+\int_n^x u^{-2}\,\mathrm du$。乘以相应非负 Mangoldt 权并作有限求和，即有
$$
 \begin{aligned}
 \sum_{\substack{n\le x\\n\equiv a\ (q)}}\frac{\Lambda(n)}n-c\log x
 &=\frac{A(x)}x+\int_1^x\frac{A(u)-cu}{u^2}\,\mathrm du .
 \end{aligned}
$$
第一项由 (118.4) 趋于 $c$，第二项由 (119.1) 趋于 $d_{q,a}-c$。相加恰为 $d_{q,a}$，证毕。

从这里也可以看清两个结论的作用差异：仅有 $A(x)=cx+o(x)$ 不足以保证右边的积分趋于有限值；证明中的反常积分收敛恰填补了这一步。

## 119.2 删掉高次素数幂，常数随之变化

令 $B_{q,a}(x)=\sum_{p\le x,\ p\equiv a\ (q)}(\log p)/p$。在 (119.2) 左侧删去 $n=p^k$ 且 $k\ge2$ 的权。完整的待删除级数为
$$
 J_{q,a}=\sum_{\substack{p\nmid q,\ k\ge2\\p^k\equiv a\ (q)}}
                   \frac{\log p}{p^k}.
$$
它非负且收敛，因为
$$
 \sum_{p}\sum_{k\ge2}\frac{\log p}{p^k}
 =\sum_p\frac{\log p}{p(p-1)}
 \le\sum_{n\ge2}\frac{\log n}{n(n-1)}<\infty.
$$
最后一级数由 $1/[n(n-1)]\le2/n^2$ 和积分比较收敛。$p^k\le x$ 的截断双和随 $x\to\infty$ 单调增到 $J_{q,a}$。于是
$$
 B_{q,a}(x)=c\log x+K_{q,a}+o(1),\qquad
 K_{q,a}=d_{q,a}-J_{q,a}.
 \tag{119.3}
$$
注意素数幂的同余条件为 $p^k\equiv a$，并不是 $p\equiv a$。例如 $q=3,a=1$ 时，余数二的某些高次幂也必须参与删除。这一区别直接影响常数值，但不影响对数主项。

## 119.3 从 $\log p/p$ 权换成 $1/p$

**定理 119.1（固定等差类的素数倒数 Mertens 公式）。** 存在有限实数 $M_{q,a}$，使得
$$
 \sum_{\substack{p\le x\\p\equiv a\ (q)}}\frac1p
 =c\log\log x+M_{q,a}
      +o\bigl(1/\log x\bigr).
 \tag{119.4}
$$

**证明。** 在 $x\ge2$ 时，由命题 8.5 所用的倒对数恒等式，对相应素数乘以 $(\log p)/p$ 并求和，得到
$$
 P_{q,a}^{\le}(x):=\sum_{\substack{p\le x\\p\equiv a\ (q)}}\frac1p
 =\frac{B_{q,a}(x)}{\log x}
   +\int_2^x\frac{B_{q,a}(t)}{t(\log t)^2}\,\mathrm dt.
$$
记 $K=K_{q,a}$，令 $E(t)=B_{q,a}(t)-c\log t-K$，由 (119.3) 得 $E(t)=o(1)$。而 $E$ 在任意有限区间内有界，所以
$\int_2^\infty E(t)/[t(\log t)^2],\mathrm dt$ 绝对收敛。代入上式，逐项积分：
$$
 \begin{aligned}
 P_{q,a}^{\le}(x)
 &=c\log\log x+M_{q,a}
       +\frac{E(x)}{\log x}
       -\int_x^\infty\frac{E(t)}{t(\log t)^2}\,\mathrm dt,\\
 M_{q,a}
 &=c(1-\log\log2)+\frac K{\log2}
          +\int_2^\infty\frac{E(t)}{t(\log t)^2}\,\mathrm dt.
 \end{aligned}
$$
余项第一部分为 $o(1/\log x)$，第二部分的模长不超过
$\sup_{t\ge x}|E(t)|\int_x^\infty\mathrm dt/[t(\log t)^2]
=\sup_{t\ge x}|E(t)|/\log x=o(1/\log x)$。
因此 (119.4) 成立，常数亦有上面的收敛积分表示。证毕。

对同一模数的不同单位类，将 (119.4) 相减，$c\log\log x$ 消失，剩下的和具有有限极限。这里每个类的主项完全相同，却未必具有相同的常数项。下一章将把这个常数与上一章以前由 $s\downarrow1$ 得到的 Dirichlet 素数和常数联系起来。

## 习题

<div data-mb-exercise="ch119-ex01">

设 $\chi_0$ 是模二的主特征。利用 (117.4) 及第 105.5 题的 $\zeta(s)=1/(s-1)+\gamma+O(s-1)$，求 $d_{2,1}$；提示：先写出 $L(s,\chi_0)=(1-2^{-s})\zeta(s)$ 并计算对数导数。

</div>

<div data-mb-exercise="ch119-ex02">

设 $q=3$。将 $J_{3,1}$ 与 $J_{3,2}$ 分别按 $p\equiv1$ 或 $p\equiv2\pmod3$ 分类，并将对 $k\ge2$ 的几何级数求和，给出仅含素数一次求和的准确式子。

</div>

<div data-mb-exercise="ch119-ex03">

由 (119.3) 证明：对任一固定单位类 $a\bmod q$ 及固定 $\lambda>1$，
$$
 \sum_{\substack{x<p\le\lambda x\\p\equiv a\ (q)}}\frac{\log p}{p}
 \longrightarrow\frac{\log\lambda}{\varphi(q)}.
$$
再证明将和式中的 $(\log p)/p$ 换成 $1/p$，整个和乘以 $\log x$ 后也具有同一个极限。

</div>

<div data-mb-exercise="ch119-ex04">

利用 (119.4) 证明，当 $r>1$ 为固定实数时，
$$
 \sum_{\substack{x<p\le x^r\\p\equiv a\ (q)}}\frac1p
 =\frac{\log r}{\varphi(q)}+o(1/\log x).
$$
说明为什么该结论与第 119.3 题有不同的尺度。

</div>

<div data-mb-exercise="ch119-ex05">

构造一个单调不减的非负函数 $A:[1,\infty)\to\mathbb R$，满足 $A(x)/x\to c>0$，但 $\int_1^x(A(u)-cu)u^{-2}\,\mathrm du\to+\infty$。由此说明 (119.1) 的反常积分信息不能仅用 (118.4) 的点态渐近代替。

</div>
