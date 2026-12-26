# 第一章　从算子关系构造 Ore 扩张

在有理函数上，先乘以 $t$ 再求导，会比先求导再乘以 $t$ 多出原来的函数。如果把求导写作 $x$，这个差别表现为 $xt=tx+1$。要把这种关系用作乘法，必须先保证多项式能唯一地写成系数在左的形式，并且任意三个因子无论怎样加括号都得到同一结果。

## 1.1　一个系数越过变量时发生什么

取结合有幺环 $R$，环同态均保幺。固定环自同态 $\sigma:R\to R$，这里“自同态”只指从 $R$ 到自身的同态。加法映射 $\delta:R\to R$ 称为 **$\sigma$-导子**，若对任意 $a,b\in R$ 有
$$
\delta(ab)=\sigma(a)\delta(b)+\delta(a)b.
\tag{1.1}
$$
当 $\sigma$ 为恒等时，就是普通导子。取 $a=b=1$，由 $\sigma(1)=1$ 得 $\delta(1)=0$。

把变量与系数的关系规定为
$$
xr=\sigma(r)x+\delta(r) \qquad (r\in R).
\tag{1.2}
$$
对 $x(ab)$ 直接用 (1.2)，结果是 $\sigma(ab)x+\delta(ab)$。若先写成 $(xa)b$，会得到 $\sigma(a)\sigma(b)x+\sigma(a)\delta(b)+\delta(a)b$。这两个式子的对应正是同态条件和 (1.1)。它说明了选用这一乘法公式的原因，下面用算子复合同时解决结合律和正形唯一性。

## 1.2　用自由左模实现乘法

**定理 1.1（Ore 扩张的构造）。** 给定 $R,\sigma,\delta$ 如上，存在含 $R$ 的有幺环 $R[x;\sigma,\delta]$，满足 (1.2)，且每个元素恰有一个有限左正形
$$
f=\sum_{i\ge0} a_i x^i,\qquad a_i\in R.
\tag{1.3}
$$
有限指只有有限多个 $a_i$ 非零，加法逐系数进行，$x^0=1$。关系 (1.2) 和 $R$ 中的乘法决定两个左正形的乘积。

**证明。** 在自由左 $R$-模 $P=\bigoplus_{i\ge0}R e_i$ 的加法群上，记 $L_r$ 为逐项左乘 $r$ 的算子。定义加法算子 $X:P\to P$，在每个分量上取
$$
X(ae_i)=\sigma(a)e_{i+1}+\delta(a)e_i
$$
并对有限和相加。在加法群的自同态环 $\operatorname{End}_{\mathbb Z}(P)$ 中，乘法是算子复合，右边的算子先作用。$L_1$ 是恒等算子，$L_rL_s=L_{rs}$。对任意 $ae_i$，由 (1.1) 有
$$
XL_r(ae_i)=\sigma(r)\sigma(a)e_{i+1}
  +\bigl(\sigma(r)\delta(a)+\delta(r)a\bigr)e_i.
$$
因而 $XL_r=L_{\sigma(r)}X+L_{\delta(r)}$。

令 $A$ 为由全体 $L_r$ 和 $X$ 生成的有幺子环。对 $i\ge0$ 归纳，将 $X^iL_b$ 写成有限和 $\sum_j L_{c_j}X^j$。$i=0$ 已是正形；从第 $i$ 步到第 $i+1$ 步，逐项用
$$
XL_{c_j}X^j=L_{\sigma(c_j)}X^{j+1}+L_{\delta(c_j)}X^j.
$$
于是对任意 $L_aX^i$ 与 $L_bX^j$，先展开中间的 $X^iL_b$，乘积又成为同类有限和。加法、负号和恒等算子也在其中，这些有限和恰构成 $A$。它从算子复合继承结合律。

因为 $X(e_i)=e_{i+1}$，有 $X^i(e_0)=e_i$。所以 $\sum_iL_{a_i}X^i$ 在 $e_0$ 的值是 $\sum_i a_i e_i$，从自由基可读出全部 $a_i$。这既证明了正形唯一，也证明 $r\mapsto L_r$ 单射。通过这个嵌入把 $R$ 视为 $A$ 的子环，记 $x=X$，所求环就是 $A$。$\square$

这里使用的是加法算子环。若 $R$ 非交换，逐项左乘本身一般不与所有左标量作用交换。在零环情形，$P$ 和构成的扩张都是零环，(1.3) 仍给唯一的零元素。

## 1.3　一个满足关系的元素如何接收整个环

**定理 1.2（代入的通用性质）。** 设 $B$ 是结合有幺环，$\varphi:R\to B$ 是有幺同态，$y\in B$ 满足
$$
y\varphi(r)=\varphi(\sigma(r))y+\varphi(\delta(r))\qquad(r\in R).
\tag{1.4}
$$
则唯一存在有幺同态 $\Phi:R[x;\sigma,\delta]\to B$，其在 $R$ 上为 $\varphi$，且 $\Phi(x)=y$。

**证明。** 唯一的候选是 $\Phi(\sum_i a_i x^i)=\sum_i\varphi(a_i)y^i$。它保加法与幺。若 $x^i b=\sum_j c_j x^j$ 是定理 1.1 中逐次左乘 $x$ 得到的正形，则 $y^i\varphi(b)=\sum_j\varphi(c_j)y^j$。对 $i=0$ 两边都是 $\varphi(b)$；归纳步对每个 $\varphi(c_j)$ 使用 (1.4)，得到与正形化相同的系数递推。于是
$$
\Phi\bigl((a x^i)(b x^\ell)\bigr)
 =\sum_j\varphi(a)\varphi(c_j)y^{j+\ell}
 =\varphi(a)y^i\varphi(b)y^\ell.
$$
任意乘积是这些单项式乘积的有限和，所以 $\Phi$ 保乘法。所有元素由 $R$ 和 $x$ 生成，唯一性随之成立。$\square$

若另一有幺环也满足同样的通用性质，向对方的系数嵌入和指定变量分别代入，所得两个同态互为逆。这样环的结构与选用哪一个自由模模型无关。

**例题 1.3（同一条关系的两种实现）。** 令 $k$ 为域。取 $R=k[t]$、$\sigma=\operatorname{id}$、$\delta=d/dt$。在加法群 $R$ 上，以 $M_r$ 表示乘以 $r$，以 $D$ 表示求导，则
$$
(DM_r)(h)=(rh)'=r'h+r h', \qquad h\in R.
$$
由通用性质，$r\mapsto M_r$、$x\mapsto D$ 给出一个环同态。在环本身内，连续两次移过 $t$ 得 $x^2t=tx^2+2x$。另一方面，取 $\sigma(r)(t)=r(t+1)$、$\delta=0$，并令 $T(h)(t)=h(t+1)$，则 $T M_r=M_{\sigma(r)}T$；在对应的环内得到 $x^2t=(t+2)x^2$。两个模型都由明确的交换关系给出，下一章分别在求导和移位的例子上算除法。

本章固定把系数写在左侧。若 $\sigma$ 可逆，从 (1.2) 也能解出
$$
r x=x\sigma^{-1}(r)-\delta(\sigma^{-1}(r)).
$$
这条式子把系数送向右侧，也预示了为什么两侧除法所需的假设会有差别。见[第二章](02_division_algorithms_and_ore_conditions.md)。

## 习题

[查看本章题解](SOLUTIONS.md#第一章)

<div data-mb-exercise="ch01-ex01">

**练习 1.1（导子的幂次规则）。** 在一般的 $R,\sigma,\delta$ 中证明，对任意 $r\in R$ 及整数 $n\ge1$，
$$
\delta(r^n)=\sum_{j=0}^{n-1}\sigma(r)^j\delta(r)r^{n-1-j}.
$$
说明 $n=0$ 的空和如何与 $\delta(1)$ 相容。公式中的两段幂次按所列次序相乘。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2（次数二的系数递推）。** 把 $x^2r$ 写成左正形，给出次数二、一次、零次的三个系数。推导中分别保留 $\sigma\circ\delta$ 与 $\delta\circ\sigma$。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3（平移变量去掉一个导子）。** 固定 $u\in R$，令 $\delta(r)=ur-\sigma(r)u$。验证 (1.1)。在 $R[x;\sigma,\delta]$ 中置 $y=x-u$，用通用性质写出它与 $R[z;\sigma,0]$ 的两个互逆同态。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4（平移算子模型的一个乘积）。** 取 $R=\mathbb Q[t]$、$\sigma(r)(t)=r(t+1)$、$\delta=0$。把 $(x+t)(tx+1)$ 写成左正形，再在例题 1.3 的平移算子模型中把乘积作用到任意 $h(t)$，核对三个系数。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5（算子模型何时保留所有正形）。** 对例题 1.3 的求导模型，设 $M_t$ 为乘以 $t$。证明 $D^iM_t-M_tD^i=iD^{i-1}$（$i\ge1$），再用反复与 $M_t$ 取交换子证明特征零时的求导模型为单射。若 $k$ 的特征为素数 $p$，求出一个非零的环元素，它在这个模型里作用为零。

</div>
