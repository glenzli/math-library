# 第六十八章：两个方向的费用能同时趋于零，怎样补出一个新的极限点

把缺掉的极限点画在空间外，还不能说明它和任意旧点之间相距多少。更实在的做法是先用两张费用表，记录从未知点出发与走到未知点的距离。若两张表彼此伴随，能找到一列往返费用都趋零的旧点；在普通对称度量中，这恰好给出该极限点的全部距离数据。接下来会直接从距离表算出补全的度量，不先假定一个更大的空间。

## 68.1 伴随模定义的广义点

本节假定 $(X,d)$ 是非空的通常度量空间，距离有限且对称；单点空间写作 $1$。用[第六十七章](67_lawvere_metric_modules_and_inf_sum_composition.md)的约定，模 $\varphi:1\nrightarrow X$、$\psi:X\nrightarrow1$ 可分别当成一元函数。它们互为左右伴随，当且仅当
$$
 \inf_{x\in X}(\varphi(x)+\psi(x))=0,\qquad
 d(x,y)\le \psi(x)+\varphi(y)\quad(x,y\in X).
 \tag{68.1}
$$
第一式来自单点上的单位不等式；第二式来自只经过单点的余单位不等式。两个函数仍必须分别满足模的传播条件，不能只列写 (68.1) 就忽略距离对此有何限制。

**定理 68.1。** 对称度量空间上的伴随模对恰由 Cauchy 序列给出：若 $x_n$ 是这类序列，则它给
$$
 \varphi(y)=\psi(y)=\lim_n d(x_n,y).
 \tag{68.2}
$$
反过来每一对伴随模都可以这样取得。

**证明。** 若给定伴随对，由 (68.1) 选 $x_n$ 使 $\varphi(x_n)+\psi(x_n)<2^{-n}$（$n\ge1$）。由两个函数的传播条件及距离有限，两张表处处取有限值。第二个伴随条件给 $d(x_n,x_m)\le\psi(x_n)+\varphi(x_m)$，故该列 Cauchy。保持 $y$ 固定，传播条件和余单位给
$$
 \varphi(y)-\varphi(x_n)\le d(x_n,y)\le\varphi(y)+\psi(x_n).
$$
让 $n$ 趋向无穷得左权 $\varphi$ 的公式；反过来交换行程方向，得到 $\psi(y)-\psi(x_n)\le d(y,x_n)\le\psi(y)+\varphi(x_n)$，由对称性两张表有同一极限。

反向给定 Cauchy 序列，$d(x_n,y)$ 对每个固定 $y$ 是实 Cauchy 列，由三角不等式取极限得到传播条件。再从 $d(x,y)\le d(x,x_n)+d(x_n,y)$ 得余单位；单位则由 $\varphi(x_n)=\lim_m d(x_m,x_n)\to0$ 得到。这里右边先固定 $n$ 取 $m$ 的极限，再让 $n$ 变动，并不是把两个下标混成一次未经控制的取极限。$\square$

## 68.2 距离表之间也能求距离

记 $\widehat X$ 为 (68.2) 所得的左权集合，使用
$$
 \delta(\varphi,\chi)=\sup_{y\in X}|\varphi(y)-\chi(y)|,\qquad
 \iota(x)=d(x,-).
 \tag{68.3}
$$
左、右权在此相等。由定理 68.1 的传播条件和 (68.1)，对固定的 $x$ 有
$$
 \delta(\iota(x),\varphi)=\varphi(x).
 \tag{68.4}
$$
确实，两不等式分别给 $\varphi(y)-d(x,y)\le\varphi(x)$ 与 $d(x,y)-\varphi(y)\le\varphi(x)$；在 $y=x$ 取到上界。这同时表明任意两权的距离有限：用任一点 $x$ 作参照，有 $\delta(\varphi,\chi)\le\varphi(x)+\chi(x)$。对称性、三角不等式和零距离时逐点相同则直接由上确界公式给出。因此 $\widehat X$ 是普通度量空间，且 $\iota$ 等距。

**定理 68.2。** $\iota:X\to\widehat X$ 是通常的度量完备化：像稠密，$\widehat X$ 完备。到任意完备度量空间的不增距映射从 $X$ 唯一延拓到 $\widehat X$。

**证明。** 对任一 $\varphi$ 取定理 68.1 给的序列 $x_n$，则 $\varphi(x_n)\to0$；(68.4) 给稠密性。若 $(\varphi_n)_n$ 是 $\widehat X$ 中的 Cauchy 列，可取 $x_n$ 使 $\delta(\iota(x_n),\varphi_n)<2^{-n}$。因为 $\iota$ 等距，三角不等式说明 $(x_n)_n$ 在 $X$ 中是 Cauchy 的。取其由 (68.2) 所给的权 $\varphi$，又由 (68.4) 知 $\delta(\iota(x_n),\varphi)\to0$，故 $\varphi_n\to\varphi$。

若 $f:X\to Z$ 不增距而 $Z$ 完备，给每个 $\varphi$ 取逼近它的旧点列 $x_n$，以 $\lim_n f(x_n)$ 定义延拓值。任何另一逼近列 $y_n$ 都满足 $d(x_n,y_n)\to0$，因为两列的像都趋于 $\varphi$；故极限不依赖选择。用近似点对之间的不增距估计并取极限得延拓仍不增距。任何此类延拓连续，又与 $f$ 在稠密子空间上一致，因而唯一。$\square$

空空间没有伴随模对，因为第一式要求空下确界为零；它的完备化仍为空。在非对称情形中左右权不应预先合成同一份表，习题末尾展示了一个仍可从往返距离求表示点的条件。

## 习题

<div data-mb-exercise="ct-68-1">

**68.1** 对 $X=\mathbb Q$ 的通常度量，验证 $\varphi(q)=\psi(q)=|q-\sqrt2|$ 给出伴随模对，但没有任何 $x\in X$ 代表它。

</div>

<div data-mb-exercise="ct-68-2">

**68.2** 对非空度量空间固定 $x_0$ 与 $c>0$。证明 $\varphi(y)=d(x_0,y)+c$ 是从单点出发的模，却不可能是任何伴随对的左权。单凭不增距条件为什么不够？

</div>

<div data-mb-exercise="ct-68-3">

**68.3** 若两条 Cauchy 序列 $(x_n)_n$ 和 $(y_n)_n$ 分别定义权 $\varphi,\chi$，证明 $\delta(\varphi,\chi)=\lim_n d(x_n,y_n)$，并由此说明等价 Cauchy 序列给同一个权。

</div>

<div data-mb-exercise="ct-68-4">

**68.4** 若 $X$ 有可数稠密子集 $D$，证明 $\iota[D]$ 在 $\widehat X$ 中稠密。允许对一个权先选逼近的 $x\in X$，再用 $D$ 逼近它，写出显式误差界。

</div>

<div data-mb-exercise="ct-68-5">

**68.5** 对一个距离有限的 Lawvere 空间 $X$，假设 $d_s(x,y)=\max\{d(x,y),d(y,x)\}$ 是完备的普通度量。证明任何伴随模对 $\varphi,\psi$ 都由某个旧点给出为 $\varphi(y)=d(x,y)$ 与 $\psi(y)=d(y,x)$；不要假定两张表相等。

</div>

[查看本章题解](SOLUTIONS.md#第六十八章)
