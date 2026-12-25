# 第一百二十八章　孪生素数为什么至多有平方对数的密度：Selberg 筛上界的一次完整应用

上一章已经把有限筛的主要二次型化为倒数和 $1/G$。当同时要求 $n,n+2$ 为素数，每个较小奇素数都要排除两个剩余类，而素数二只能排除其中一个。这会使 $G$ 至少具有双重对数增长。为严格得到上界，还必须选一个随计数范围增长的筛参数，使二次权展开之后的区间取整误差确实小于主项量级。

## 128.1 孪生素数的筛参数以及误差控制

记
$$
 \pi_2(x)=\#\{p\le x:p\text{ 为素数且 }p+2\text{ 也为素数}\}.
$$
取 $x\ge16$，令 $D=x^{1/4}$、$\mathcal P=\{p:p\le D\}$，$\mathcal A=\{1,\ldots,\lfloor x\rfloor\}$。对每个这样的素数排除余数零与负二，即 $\Omega_p=\{0,-2\}\pmod p$。模二两个余数相同、其他素数则不同，所以
$$
 \rho(2)=1,\qquad\rho(p)=2\ (p>2),\qquad g(p)=\rho(p)/p<1 .
$$
如果孪生素数对的第一项 $p>D$，两项都大于任意筛素数，故它通过全部筛选。第一项 $p\le D$ 的情况至多有 $D$ 个，因此
$$
 \pi_2(x)\le D+S(\mathcal A,\mathcal P).
 \tag{128.1}
$$
为应用 (127.2)，取第 127.3 节的最优权。由 (127.6)，每个素因子对应的权重界为 $1/(1-g(p))\le3$（素数二为二，素数三为三，更大的素数严格小于三）。于是 $|\lambda_d|\le3^{\omega(d)}$，其中 $\omega(d)$ 表示不同素因子个数。又 $\rho(d)\le2^{\omega(d)}$，且
$\rho([d,e])\le\rho(d)\rho(e)$（共同素因子在左边出现一次、右边出现两次，每个因子均不小于一）。所以余项满足
$$
 \sum_{d,e\in\mathcal D}|\lambda_d\lambda_e|\rho([d,e])
 \le\left(\sum_{d\in\mathcal D}6^{\omega(d)}\right)^2.
$$
对无平方因子的 $d$，$6^{\omega(d)}$ 等于有序六重约数函数 $\tau_6(d)$（见第 103 章）：每个不同素因子恰放进六个因子之一。用非负计数，
$$
 \sum_{d\le D}\tau_6(d)
 =\#\{(u_1,\ldots,u_6)\in\mathbb Z_{\ge1}^6:u_1\cdots u_6\le D\}
 \le D\left(\sum_{u\le D}\frac1u\right)^5
 =O(D(1+\log D)^5).
$$
不等式是先固定前五个因子，第六个的可能个数至多 $D/(u_1\cdots u_5)$，然后将求和范围放大为每个 $u_i\le D$。故 (127.2) 给
$$
 S(\mathcal A,\mathcal P)\le\frac{x}{G}
              +O\bigl(D^2(1+\log D)^{10}\bigr).
 \tag{128.2}
$$

## 128.2 双重对数增长来自两个平方自由因子的组合

对奇素数，$1/h(p)=2/(p-2)\ge2/p$。而对任何不超过 $D$ 的正奇无平方因子整数 $r$，其全部素因子不超过 $D$，故 $r\in\mathcal D$。在 $G$ 中只取这些项，得到
$$
 G\ge\sum_{\substack{r\le D\\r\text{ 奇且无平方因子}}}
                    \frac{2^{\omega(r)}}r.
 \tag{128.3}
$$
接下来证明右边至少是 $\log^2D$ 量级。

**引理 128.1。** 定义 $a(n)=\mu(n)^2 2^{\omega(n)}\mathbf 1_{n\text{ 奇}}$（$a(1)=1$）。存在正常数 $C$，使
$$
 \sum_{n\le D}\frac{a(n)}n\sim C(\log D)^2,
 \qquad
 C=\frac18\prod_{p>2}(1+2/p)(1-1/p)^2>0.
 \tag{128.4}
$$

**证明。** 构造乘性函数 $f$，令其素数幂的有限生成式为
$$
 \begin{aligned}
 \sum_{j\ge0} f(2^j)u^j&=(1-u)^2,\\
 \sum_{j\ge0} f(p^j)u^j&=(1+2u)(1-u)^2
                      =1-3u^2+2u^3\quad(p>2).
 \end{aligned}
$$
每个局部常数项皆为一，未列出的高次系数为零。由 $\tau_2$ 的素数幂生成级数 $(1-u)^{-2}$，比较各素数幂（乘性函数的 Dirichlet 卷积仍乘性，可由约数的互素分解得到），知 $a=f*\tau_2$，即 $a(n)=\sum_{d\mid n}f(d)\tau_2(n/d)$。且
$$
 \sum_{n\ge1}\frac{|f(n)|}{n}
 = (1+2/2+1/4)\prod_{p>2}(1+3/p^2+2/p^3)<\infty.
$$
这里正项 Euler 乘积的有限截断随素数集合增大而增至左边总和，且用 $1+v\le e^v$ 及 $\sum_{n\ge2}n^{-2}<\infty$ 得有限上界。

另一方面令 $H(y)=\sum_{n\le y}1/n=\log y+O(1)$（$y\ge1$，由调和和的积分比较）。对 $y\ge1$，
$$
 \begin{aligned}
 B(y)&=\sum_{n\le y}\frac{\tau_2(n)}n
      =\sum_{d\le y}\frac1d H(y/d)\\
 &=\sum_{d\le y}\frac{\log(y/d)}d+O(H(y))
 =\int_1^y\frac{H(t)}t\,\mathrm dt+O(H(y))\\
 &=\tfrac12(\log y)^2+O(1+\log y).
 \end{aligned}
$$
积分式来自 $\log(y/d)=\int_d^y\mathrm dt/t$ 后交换有限和。故由卷积公式，
$$
 \frac1{(\log D)^2}\sum_{n\le D}\frac{a(n)}n
 =\sum_{d\le D}\frac{f(d)}d\frac{B(D/d)}{(\log D)^2}
 \longrightarrow\tfrac12\sum_{d\ge1}\frac{f(d)}d.
$$
对每个固定 $d$，最后的归一化 $B(D/d)$ 趋于 $1/2$；若 $d>D$ 置该项为零，全部归一化因子在 $D\ge2$ 时有同一常数界，因 $1\le D/d\le D$ 时 $B(D/d)=O((1+\log D)^2)$。因此 $\sum|f(d)|/d$ 的收敛允许逐项取极限。由绝对收敛，剩余有符号和可用 Euler 乘积表示，得
$$
 \tfrac12\sum_{d\ge1}\frac{f(d)}d
 =\tfrac12(1-1/2)^2\prod_{p>2}(1+2/p)(1-1/p)^2
 =C.
$$
每个局部因子严格正，为 $1+O(p^{-2})$，所以剩余无穷乘积严格正（尾部实对数的绝对和收敛，前面有限多个正因子不改变非零性）。证毕。

## 128.3 上界与一个收敛的素数倒数和

**定理 128.2（孪生素数的上界）。** 当 $x\to\infty$，
$$
 \pi_2(x)=O\bigl(x/(\log x)^2\bigr).
 \tag{128.5}
$$

**证明。** 综合 (128.3)、(128.4)，对充分大的 $D$ 有 $G\ge c_0(\log D)^2$，其中 $c_0>0$。取 $D=x^{1/4}$，故 $x/G=O(x/(\log x)^2)$。式 (128.2) 的误差为 $O(x^{1/2}(1+\log x)^{10})=o(x/(\log x)^2)$，因为任意固定幂次对数都比正幂 $x^{1/2}$ 长得慢。式 (128.1) 的额外项为 $x^{1/4}=o(x/(\log x)^2)$，从而得到 (128.5)。证毕。

**推论 128.3（Brun 的收敛结论）。** 存在正实数 $B$ 使
$$
 \sum_{\substack{p\text{ 素数}\\p+2\text{ 素数}}}
      \left(\frac1p+\frac1{p+2}\right)=B<\infty.
$$

**证明。** 对 $y\ge2$，用 $1/p=1/y+\int_p^y\mathrm dt/t^2$ 逐个素数求和，得
$$
 \sum_{\substack{p\le y\\p,p+2\text{ 素数}}}\frac1p
 =\frac{\pi_2(y)}y+\int_2^y\frac{\pi_2(t)}{t^2}\,\mathrm dt .
$$
由 (128.5)，第一项趋零，而积分的尾部被常数乘 $\int_{t_0}^\infty\mathrm dt/[t(\log t)^2]$ 控制，后者收敛，故第一类倒数和有限。对第二类因 $1/(p+2)\le1/p$，由非负项比较其和亦收敛，两者相加有限且为正（存在三与五这样的孪生对）。证毕。

这里并没有给出 $\pi_2(x)$ 的同阶下界，也没有证明存在无穷多孪生素数。在证明中同时避开小素数的条件只是两个整数为大素数的必要条件；筛留下的整数还可能包含大量合数。平方权允许我们有效估计上界，却不能把这些剩余个体全当成素数。

## 习题

<div data-mb-exercise="ch128-ex01">

对孪生素数的排除余数，取 $\mathcal P=\{2,3\},D=3$，求 $h(2),h(3),G$ 及最优权 $\lambda_2,\lambda_3$，并直接核对 $Q=1/G$。

</div>

<div data-mb-exercise="ch128-ex02">

固定非零正偶数 $k$，考虑 $n,n+k$ 同为素数的计数 $\pi_k(x)$。证明除去有限多个 $p\mid k$ 的素数，其他筛素数仍排除两个不同余数。将 (128.3) 的下界限制为与 $k$ 互素的奇平方自由整数，修改引理 128.1 的局部生成式，并证明 $\pi_k(x)=O_k(x/(\log x)^2)$。

</div>

<div data-mb-exercise="ch128-ex03">

若 $k$ 为固定正奇数，证明 $n,n+k$ 同为素数且 $n\ge2$ 时只能有一组候选。说明使用模二排除余数会发生什么情况。

</div>

<div data-mb-exercise="ch128-ex04">

由定理 128.2 证明，对于充分大的 $x$，
$$
 \sum_{\substack{p>x\\p,p+2\text{ 素数}}}\frac1p=O(1/\log x).
$$
这里的尾和是真正的无穷尾和，不是某个有限截断。

</div>

<div data-mb-exercise="ch128-ex05">

固定任意有限筛素数集 $\mathcal P$，对每个素数排除 $0,-2$ 两类（模二时同一类）。证明存在无穷多个整数 $n$ 通过全部筛选，却使 $n$ 与 $n+2$ 两者都是合数。提示：选择两个不同的、不在 $\mathcal P$ 内的素数，再用中国剩余定理加入两个整除条件。

</div>
