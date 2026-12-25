# 第一百一十六章　素数在互素剩余类中的分布：Euler 对数怎样读取一条等差数列

知道每个与模数互素的剩余类可以包含任意大的整数，还不意味着其中存在任意大的素数。我们需要将级数中所有素数的贡献分成若干条等差数列，并分辨哪一部分可以无界增长。主特征的 Euler 对数具有明确的对数发散项；上一章保证其他 L 函数的一处值不是零，使其对数没有相同的发散。利用特征正交，便能把这个增长项精确分配给各个互素剩余类。

## 116.1 Euler 对数的高次素数项保持有界

固定 $q\ge2$，仍写 $h=\varphi(q)$、$G=U(q)$。在实 $s>1$ 上，定义
$$
 \ell_\chi(s)=\sum_{p\nmid q}\sum_{k\ge1}
                     \frac{\chi(p)^k}{kp^{ks}}.
$$
该级数在 $s>1$ 绝对收敛，并且在任意 $s\ge1+\delta$（$\delta>0$）一致收敛：绝对项被 $\sum_p p^{-1-\delta}/(1-p^{-1-\delta})$ 控制。它由圆盘 $|z|<1$ 内的恒等式 $\exp(\sum_{k\ge1}z^k/k)=(1-z)^{-1}$ 与 Euler 乘积给出
$$
 \exp(\ell_\chi(s))=L(s,\chi).
 \tag{116.1}
$$
上述圆盘恒等式可由对幂级数逐项求导得到：指数项的对数导数为 $(1-z)^{-1}$，乘以 $1-z$ 后导数为零，且在零处值为一。

把一阶素数项从 $\ell_\chi$ 中取出，得到
$$
 \ell_\chi(s)=\sum_{p\nmid q}\frac{\chi(p)}{p^s}+R_\chi(s),\qquad
 |R_\chi(s)|\le\sum_p\frac{p^{-2}}{1-p^{-1}}\le\sum_{n\ge2}\frac1{n(n-1)}=1.
 \tag{116.2}
$$
界与 $s>1$ 无关，且同一收敛级数还控制 $s\downarrow1$ 时的逐项极限，所以 $R_\chi(s)$ 趋于有限复数。

**命题 116.1。** 当实 $s\downarrow1$ 时，
$$
 \sum_{p\nmid q}\frac{\chi(p)}{p^s}=
 \begin{cases}
 \log\dfrac1{s-1}+O_q(1),&\chi=\chi_0,\\
 O_{q,\chi}(1),&\chi\ne\chi_0.
 \end{cases}
 \tag{116.3}
$$
非主情形左边甚至具有有限的单侧极限。

**证明。** 对主特征，$\ell_{\chi_0}$ 是实数，由 (116.1) 它等于实对数 $\log L(s,\chi_0)$。由命题 110.1，$L(s,\chi_0)=h/[q(s-1)]+O_q(1)$，所以取对数给 $\ell_{\chi_0}(s)=\log(1/(s-1))+\log(h/q)+o(1)$。再用 (116.2) 即得主情形。

对非主特征，(115.4) 保证 $L(1,\chi)\ne0$，且 $L$ 在一处全纯。必须小心复对数的分支：选一个复数 $z_0$ 满足 $e^{z_0}=L(1,\chi)$，令 $u(s)=L(s,\chi)/L(1,\chi)-1$。在一处足够小的圆盘内 $|u(s)|<1/2$，级数
$$
 g(s)=z_0+\sum_{m\ge1}\frac{(-1)^{m+1}}m u(s)^m
$$
一致收敛并满足 $e^{g(s)}=L(s,\chi)$，其中 $g(s)\to z_0$。对右侧的小实区间，由 (116.1)，$\ell_\chi(s)-g(s)\in2\pi i\mathbb Z$；二者连续，而此区间连通，故差值是同一个常数。于是 $\ell_\chi(s)$ 有有限单侧极限。结合 (116.2) 余项的极限，即证明非主情形。证毕。

## 116.2 用有限特征正交隔离一个剩余类

对 $a\in G$，利用第 59.1 节的延拓引理得到正交恒等式
$$
 \frac1h\sum_{\chi\bmod q}\overline{\chi(a)}\chi(b)
 =\begin{cases}1,&b=a,\\0,&b\ne a\end{cases}
 \qquad(b\in G).
 \tag{116.4}
$$
若 $b=a$，每项为一。否则 $ba^{-1}$ 的阶大于一，由循环子群特征延拓，存在 $\chi_1$ 在该元素上非平凡；以 $\chi\chi_1$ 重排全部特征，和被乘以 $\chi_1(ba^{-1})\ne1$，所以和为零。

**定理 116.1（Dirichlet 算术级数定理及加权分布）。** 若 $\gcd(a,q)=1$，则
$$
 P_{q,a}(s):=\sum_{p\equiv a\pmod q}p^{-s}
 =\frac1{\varphi(q)}\log\frac1{s-1}+C_{q,a}+o(1)
 \qquad(s\downarrow1),
 \tag{116.5}
$$
其中 $C_{q,a}$ 为有限实常数。特别地，该剩余类含有无穷多个素数，而且 $\sum_{p\equiv a\pmod q}1/p$ 发散。

**证明。** 将 (116.4) 在 $b=p\bmod q$ 处代入，乘以 $p^{-s}$ 对全部 $p\nmid q$ 求和。绝对收敛保证有限特征求和可交换，于是
$$
 P_{q,a}(s)=\frac1h\sum_\chi\overline{\chi(a)}
                           \sum_{p\nmid q}\chi(p)p^{-s}.
$$
主项只来自 $\chi_0$，其系数为 $1/h$；由命题 116.1 的证明，减去该对数主项后每项都有有限极限。左边为实数，所以余项的极限 $C_{q,a}$ 也为实数，得到 (116.5)。当 $s\downarrow1$ 时左边趋于无穷。若相应素数只有有限多个，或其倒数级数收敛，则 $P_{q,a}(s)\le\sum_{p\equiv a\pmod q}1/p<\infty$，矛盾。证毕。

互素条件不是一种方便的简化。如果 $d=\gcd(a,q)>1$，每个 $a\bmod q$ 的整数都被 $d$ 整除；若这样的整数为素数，则只能等于 $d$（且 $d$ 本身为素数），所以至多有一个。

## 116.3 Dirichlet 密度和按计数定义的密度

对素数子集 $S$，若下列极限存在，定义它在素数中的 Dirichlet 密度为
$$
 \delta_D(S)=\lim_{s\downarrow1}
 \frac{\sum_{p\in S}p^{-s}}{\sum_p p^{-s}}.
$$
普通素数和在实 $s>1$ 的同一展开给 $\sum_p p^{-s}=\log(1/(s-1))+O(1)$，只需取命题 116.1 的主情形并补回有限多个 $p\mid q$。故 (116.5) 等价地给出
$$
 \delta_D(\{p:p\equiv a\pmod q\})=\frac1{\varphi(q)}
 \quad(\gcd(a,q)=1).
$$

例如模八的素数单位类为一、三、五、七。四类的 Dirichlet 密度均为 $1/4$，因而属于任意两个指定单位类的素数集合的密度为 $1/2$（不同类不交）。按素数个数定义的自然密度则是 $\lim_{x\to\infty}\#\{p\in S:p\le x\}/\#\{p:p\le x\}$（若极限存在）。但本章只利用实轴 $s\downarrow1$ 的加权极限，并未估计截断到 $x$ 的素数个数 $\#\{p\le x:p\equiv a\pmod q\}$ 的渐近式。后者涉及更强的等差数列素数定理（具有 $x/\log x$ 量级），不能简单把这里的对数主项改写成那个结论。

## 习题

<div data-mb-exercise="ch116-ex01">

取模四非主实特征 $\chi$。证明
$$
 \lim_{s\downarrow1}\left(\sum_{p\equiv1\ (4)}p^{-s}
                          -\sum_{p\equiv3\ (4)}p^{-s}\right)
 =\log(\pi/4)-\sum_{p\ne2}\sum_{k\ge2}\frac{\chi(p)^k}{kp^k}.
$$
证明右侧第二项绝对收敛；这里不要求给出普通截断素数和的极限。

</div>

<div data-mb-exercise="ch116-ex02">

模三的素数单位类为一和二。利用第 114.1 题的 $L(1,\chi)$ 及 (116.2)，求 $\ell_\chi(s)$ 在 $s\downarrow1$ 的极限，再证明两类素数和的归一化比例都趋于 $1/2$。

</div>

<div data-mb-exercise="ch116-ex03">

对 $q=12$ 的十二个剩余类，指出哪些类由定理 116.1 确知含有无穷多个素数，哪些类只可能含有有限多个素数，并逐类列出后者实际所含的素数。

</div>

<div data-mb-exercise="ch116-ex04">

考虑满足 $p^2\equiv1\pmod{16}$ 的素数集合。求单位类中的全部解并计算它的 Dirichlet 密度，证明该集合的素数倒数和发散。

</div>

<div data-mb-exercise="ch116-ex05">

对互素类 $a\bmod q$，证明下列带素数幂条件的恒等式：
$$
 \sum_{\substack{p\nmid q, k\ge1\\p^k\equiv a\pmod q}}
          \frac1{kp^{ks}}
 =\frac1h\sum_{\chi\bmod q}\overline{\chi(a)}\ell_\chi(s)
 \qquad(s>1).
$$
再证明左边与 $P_{q,a}(s)$ 的差是取值于 $[0,1]$ 的量且在 $s\downarrow1$ 有有限极限。由此解释为何筛选素数幂能够产生与筛选素数本身相同的对数主项。

</div>
