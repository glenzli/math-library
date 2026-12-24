# 第五十七章　圆分域的素理想分解：有限域中的 Frobenius 轨道

即使一个有理素数 $\ell$ 在整数环中不发生分歧，它在扩张中也可能保持为一个素理想，或分成多个素理想。一般圆分域恰好可以把这种变化完全转译为有限群中的一个阶数：只要 $\ell$ 不整除单位根的阶 $n$，每个剩余域的次数便是 $\ell$ 在模 $n$ 单位群中的乘法阶。本章直接分析有限域本原单位根的 Frobenius 轨道，并利用上一章已经证明的圆分整数环，把多项式分解提升为严格的理想分解。

## 57.1 整数环模素数：何时真的等于多项式商环

固定整数 $n\ge2$，令
$$
 K_n=\mathbb Q(\zeta_n),\qquad
 A_n=\mathcal O_{K_n}=\mathbb Z[\zeta_n] .
$$
由[第五十六章](56_general_cyclotomic_integer_ring_coprime_discriminant_tensor.md)的整基定理，$1,\zeta_n,\ldots,\zeta_n^{\varphi(n)-1}$ 是整数环的一组基。故评价映射 $T\mapsto\zeta_n$ 给出
$$
 A_n\simeq\mathbb Z[T]/(\Phi_n(T)).
$$
进一步模任意有理素数 $\ell$，得到
$$
 \boxed{A_n/\ell A_n
        \simeq\mathbb F_\ell[T]/(\overline{\Phi_n}(T)).}
 \tag{57.1}
$$
这个等式依赖于整数环确实由 $\zeta_n$ 整数生成。若仅知某个数域的一个整元素 $\theta$，但 $\mathbb Z[\theta]$ 不是实际整数环，则同样的表示只能给出该子环的模 $\ell$ 结构，不能无条件替代整个整数环的模 $\ell$ 结构。

从此先假设 $\ell\nmid n$。在 $\mathbb F_\ell[T]$ 中，$T^n-1$ 与导数 $nT^{n-1}$ 互素，因而所有 $n$ 次单位根均为单根。将整数恒等式
$$
 T^n-1=\prod_{d\mid n}\Phi_d(T)
$$
模 $\ell$ 化简可知，每个 $\overline{\Phi_d}$ 的根都是单根，不同因子的根集合彼此不交。进一步，$\overline{\Phi_n}$ 的根恰为阶等于 $n$ 的单位根：若其根 $\alpha$ 的阶是 $d<n$ 且 $d\mid n$，则它也是 $T^d-1$ 的根，进而落入某个 $\overline{\Phi_e}$（$e\mid d$）的根集合，与上述互不相交矛盾。反之若 $\alpha$ 阶为 $n$，它必属于乘积中的一个因子，而任何适当真因子对应的根皆满足 $\alpha^d=1$，故只能属于 $\overline{\Phi_n}$。

## 57.2 Frobenius 轨道与有限域因子次数

令 $\alpha$ 为代数闭包 $\overline{\mathbb F}_\ell$ 中一个阶为 $n$ 的单位根。Frobenius 映射
$$
 F:x\longmapsto x^\ell
$$
为代数闭包的自同构（特征素数下它是单射域同态，而代数闭包保证方程 $X^\ell-y=0$ 总有根，故满射），且固定 $\mathbb F_\ell$。它保持本原 $n$ 次单位根的集合，因为 $\ell$ 与 $n$ 互素。

设
$$
 f=\operatorname{ord}_n(\ell)
 =\min\{j\ge1:\ell^j\equiv1\pmod n\}.
 \tag{57.2}
$$
由于 $\alpha$ 的阶为 $n$，对每个正整数 $j$，
$$
 F^j(\alpha)=\alpha
 \quad\Longleftrightarrow\quad
 \alpha^{\ell^j-1}=1
 \quad\Longleftrightarrow\quad
 n\mid\ell^j-1 .
$$
所以 $\alpha$ 的 Frobenius 轨道长度恰为 $f$，而这对于任一本原根都成立。

**引理。** 对任意 $\alpha\in\overline{\mathbb F}_\ell$，若其 Frobenius 轨道的长度为有限正整数 $f$，则其在 $\mathbb F_\ell$ 上的首一最小多项式为
$$
 \prod_{j=0}^{f-1}(T-\alpha^{\ell^j}).
 \tag{57.3}
$$

**证明。** Frobenius 循环置换乘积中的全部根，故乘积的每个系数 $c$ 满足 $c^\ell=c$。方程 $T^\ell-T=0$ 恰有 $\mathbb F_\ell$ 的 $\ell$ 个根，因此系数属于 $\mathbb F_\ell$。该乘积有 $\alpha$ 为根，所以被最小多项式整除。反过来，任意 $\mathbb F_\ell$ 系数且以 $\alpha$ 为根的多项式，经过 Frobenius 后仍以 $\alpha^\ell$ 为根；反复应用，得到轨道中全部 $f$ 个不同的根。故最小多项式次数至少为 $f$，而乘积已经具有次数 $f$，两者必相等。证毕。

由引理，$\overline{\Phi_n}$ 分解成
$$
 \overline{\Phi_n}(T)=g_1(T)\cdots g_g(T),
 \qquad g=\frac{\varphi(n)}{f},
 \tag{57.4}
$$
其中各 $g_i$ 为互不相同的首一不可约多项式，且全部具有次数 $f$。每个因子对应于本原根集合中一个 Frobenius 轨道。

更具体地，固定 $\alpha$ 后，本原根可写作 $\alpha^a$，其中 $a$ 遍历 $(\mathbb Z/n\mathbb Z)^\times$。其 Frobenius 轨道由指数 $a\ell^j$ 构成，恰对应乘法群中子群 $\langle\ell\rangle$ 的陪集。因此可以不实际分解多项式，就预知不可约因子个数与各因子次数。

## 57.3 从因子得到素理想与剩余域

对每个 $g_i$，任选一个整数系数首一提升 $\widetilde g_i$，即将全部系数从 $\mathbb F_\ell$ 提升到 $\mathbb Z$。定义整数环中的理想
$$
 \mathfrak p_i=(\ell,\widetilde g_i(\zeta_n))\subset A_n .
 \tag{57.5}
$$
该理想不依赖具体提升，因为两种提升的差是 $\ell$ 的倍数。

**定理。** 当 $\ell\nmid n$ 时，记 $f,g$ 如 (57.2)–(57.4)，则
$$
 \boxed{\ell A_n=\mathfrak p_1\cdots\mathfrak p_g,\qquad
         A_n/\mathfrak p_i\simeq\mathbb F_{\ell^f}.}
 \tag{57.6}
$$
各 $\mathfrak p_i$ 互不相同，恰是全部位于 $\ell$ 上方的素理想。

**证明。** 由 (57.1)，再模掉 $\widetilde g_i(\zeta_n)$，得到
$$
 A_n/\mathfrak p_i\simeq\mathbb F_\ell[T]/(g_i(T)),
$$
这是 $\ell^f$ 元的域，故每个 $\mathfrak p_i$ 为极大理想。由 (57.4) 和多项式中国剩余定理，
$$
 A_n/\ell A_n\simeq
 \prod_{i=1}^g\mathbb F_\ell[T]/(g_i(T)) .
$$
各坐标投影的核提升回 $A_n$ 即是 $\mathfrak p_i$。有限乘积中域的素理想恰是坐标核：一个素理想的商为整环，乘积环中互相正交的坐标幂等元不可能有两个在该商里同时非零；它们的和为一，故恰有一个坐标保留下来。这样给出全部位于 $\ell$ 上方的素理想。

各投影核的交为零，并且不同的核两两互素，所以 $\bigcap_i\mathfrak p_i=\ell A_n$，且两两互素理想的交等于其积。后者可由二理想情形 $I+J=A_n$ 时写 $1=x+y$（$x\in I,y\in J$），任何 $z\in I\cap J$ 可拆为 $zx+zy\in IJ$；随后归纳得到。故 (57.6) 成立。证毕。

这给出每个素理想的分歧指数 $e=1$（分解中每一项只出现一次）、剩余次数 $f$，以及素理想数 $g$，满足 $efg=\varphi(n)$。此处使用数域整数环中非零理想唯一分解的标准术语；具体的分解等式已经直接由商环证明。

## 57.4 算术分类与 Frobenius 自同构

由 (57.2) 和 (57.6)，有以下三个特别重要的判断。

- $\ell$ 完全分裂，即有 $\varphi(n)$ 个不同的素理想且每个剩余域都是 $\mathbb F_\ell$，当且仅当 $\ell\equiv1\pmod n$。
- $\ell$ 保持为一个素理想，即 $\ell A_n$ 本身为素理想，当且仅当 $\operatorname{ord}_n(\ell)=\varphi(n)$。这需要模 $n$ 单位群由 $\ell$ 生成。
- 中间情形下，每个因子次数相同，等于 $\ell$ 的乘法阶，而不是简单由 $\ell$ 的奇偶或大小决定。

例如取 $n=7$。素数二模七的阶为三，所以二在七次圆分整数环中分为两个不同的素理想，各剩余域有八个元素。事实上
$$
 \Phi_7(T)\equiv (T^3+T+1)(T^3+T^2+1)\pmod2 ,
$$
两个三次因子在 $\mathbb F_2$ 中没有根，所以均不可约。素数三模七的阶为六，因此三保持为一个素理想，剩余域有 $3^6$ 个元素。素数二十九模七为一，故二十九完全分裂。

另一方面，$\sigma_\ell:K_n\to K_n$ 定义为 $\sigma_\ell(\zeta_n)=\zeta_n^\ell$。它确为圆分 Galois 自同构。对任意 $x\in A_n$，写成整数多项式 $x=P(\zeta_n)$，则模 $\ell A_n$ 有
$$
 \sigma_\ell(x)=P(\zeta_n^\ell)\equiv P(\zeta_n)^\ell=x^\ell .
 \tag{57.7}
$$
因而它保持每个 $\mathfrak p_i$：若 $x$ 模 $\mathfrak p_i$ 为零，(57.7) 表明 $\sigma_\ell(x)$ 模该理想也为零，故 $\sigma_\ell(\mathfrak p_i)\subseteq\mathfrak p_i$；由于自同构将极大理想送为极大理想，这就是等号。在剩余域上，$\sigma_\ell$ 恰诱导 $x\mapsto x^\ell$。这正是圆分域中 Frobenius 自同构为何由有理素数的模 $n$ 剩余类决定。

下一章将去掉 $\ell\nmid n$ 的假设。届时 $T^n-1$ 不再平方自由，但可以把 $\ell$ 的幂次部分拆出来，它只负责分歧指数，互素部分仍负责 Frobenius 轨道与剩余次数。

## 习题

<div data-mb-exercise="ch57-ex01">

取 $n=7,\ell=2$，直接乘开 (57.4) 中的两个三次因子，核对分解并列出两个素理想及各自的剩余域大小。

</div>

<div data-mb-exercise="ch57-ex02">

对于 $K_{15}$，分别计算素数二、七、十一的乘法阶、素理想数、剩余次数与每个剩余域的元素个数。

</div>

<div data-mb-exercise="ch57-ex03">

说明在 $K_8$ 中不存在保持为单一素理想的奇素数。证明每个不是完全分裂的奇素数恰分成两个素理想。

</div>

<div data-mb-exercise="ch57-ex04">

设 $\ell\nmid n$，进一步假设 $\ell\equiv-1\pmod n$ 且 $n>2$。求素理想数与剩余次数，并说明每个本原根所在的 Frobenius 轨道是什么。

</div>

<div data-mb-exercise="ch57-ex05">

证明 (57.7) 中的同余对于包含 $\zeta_n$ 的任意整数多项式都成立，并说明该自同构在任一剩余域上的诱导映射具有精确的阶 $f$，而非仅仅阶整除 $f$。

</div>
