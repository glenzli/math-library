# 第五十五章　素数幂圆分域：Eisenstein 一致化元与导数判别式

在素数圆分域中，$\zeta_p-1$ 不仅提供局部一致化元，还帮助我们排除了整数环中所有潜在的素数分母。对于更一般的素数幂阶单位根，平移后的圆分多项式仍有同样的 Eisenstein 结构，但次数提高，判别式的指数也变得更丰富。本章首先证明素数幂圆分多项式的不可约性，并从多项式导数与根差乘积推导判别式的范数表达。然后提炼前面局部论证中真正需要的条件，证明任意 Eisenstein 一致化元生成的局部环整闭，最后与判别式分母限制结合得到完整的素数幂圆分整数环。

## 55.1 素数幂圆分多项式

设 $p$ 为任意素数（允许 $p=2$），$r\ge1$，$m=p^r$，令 $\zeta$ 为一个本原 $m$ 次复单位根。记
$$
 N=p^{r-1}(p-1),\qquad
 F_m(T)=1+T^{p^{r-1}}+\cdots+T^{(p-1)p^{r-1}}
       =\frac{T^{p^r}-1}{T^{p^{r-1}}-1}.
$$
在复数域中，分子的根恰为全部 $p^r$ 次单位根，分母的根恰为其中阶数整除 $p^{r-1}$ 的根，两类多项式均没有重根。因此商的根恰是各阶数为 $p^r$ 的本原单位根。这也说明其次数 $N$ 等于本原单位根的数量。该商就是素数幂圆分多项式 $\Phi_{p^r}(T)$。

在特征 $p$ 的多项式环中，
$$
 T^{p^r}-1=(T-1)^{p^r},\qquad
 T^{p^{r-1}}-1=(T-1)^{p^{r-1}}.
$$
由特征 $p$ 环中的多项式乘法律，约去非零的 $(T-1)^{p^{r-1}}$，得到
$$
 \Phi_{p^r}(T)\equiv (T-1)^N\pmod p.
$$
因此 $\Phi_{p^r}(T+1)$ 除首项外全部系数被 $p$ 整除，而其常数项为 $\Phi_{p^r}(1)=p$，不被 $p^2$ 整除，故由 Eisenstein 判据它不可约，$\Phi_{p^r}$ 也不可约。所以
$$
 K=\mathbb Q(\zeta),\qquad [K:\mathbb Q]=N .
$$
由于全部共轭根都在 $K$ 中，$K/\mathbb Q$ 为 Galois 扩张，自同构一一对应模 $p^r$ 的单位指数 $a$，由 $\sigma_a(\zeta)=\zeta^a$ 给出。这个 Galois 群不要求循环（例如部分二的幂次情形不是循环群），上述描述依然成立。

令 $\pi=\zeta-1$。其最小多项式为 $\Phi_{p^r}(1+T)$，可以写成
$$
 T^N+p\sum_{i=0}^{N-1}b_iT^i,\qquad b_i\in\mathbb Z,\quad b_0=1,
 \tag{55.1}
$$
与素数阶情形的局部结构完全一致。特别 $r=1$ 时恢复[第五十三章](53_prime_cyclotomic_integer_ring_via_local_uniformizer.md)的 $\pi$ 关系。

## 55.2 导数与幂基判别式

先计算任意 $\alpha$ 的幂基判别式的一般公式。若 $f$ 是 $\alpha$ 的首一可分最小多项式，次数 $N$，根为 $\alpha_1,\ldots,\alpha_N$，令 $V$ 是第 $i$ 行为
$(1,\alpha_i,\ldots,\alpha_i^{N-1})$ 的 Vandermonde 矩阵。幂基的迹矩阵恰为 $V^\mathsf TV$，故判别式为
$$
 \operatorname{disc}(1,\alpha,\ldots,\alpha^{N-1})
 =(\det V)^2=\prod_{i<j}(\alpha_j-\alpha_i)^2 .
$$
同时 $f'(\alpha_i)=\prod_{j\ne i}(\alpha_i-\alpha_j)$，将所有 $i$ 的等式相乘，每一对根差贡献一个负号，得到
$$
 \operatorname{disc}(1,\alpha,\ldots,\alpha^{N-1})
 =(-1)^{N(N-1)/2}\operatorname{Norm}_{\mathbb Q(\alpha)/\mathbb Q}(f'(\alpha)).
 \tag{55.2}
$$
这仅计算幂基的判别式；在证明整数环之前，不假设该幂基就是整基。

在当前 $f=\Phi_{p^r}$ 的情形，有多项式等式
$f(T)(T^{p^{r-1}}-1)=T^{p^r}-1$。求导后在本原根 $\zeta$ 处代入，因 $f(\zeta)=0$ 而第二因子不为零，得
$$
 f'(\zeta)=\frac{p^r\zeta^{p^r-1}}{\zeta^{p^{r-1}}-1}.
 \tag{55.3}
$$
分子范数的绝对值为 $p^{rN}$，因为单位根的范数也是单位根，绝对值为一。令 $\xi=\zeta^{p^{r-1}}$，它是本原 $p$ 次单位根。$K$ 含子域 $K_1=\mathbb Q(\xi)$，次数 $p-1$，故 $[K:K_1]=p^{r-1}$。而 $\prod_{a=1}^{p-1}(1-\xi^a)=\Phi_p(1)=p$，所以
$$
 |\operatorname{Norm}_{K/\mathbb Q}(\xi-1)|=p^{p^{r-1}}
$$
（范数传递性：在 $K_1$ 中的元素取相对范数时升到 $[K:K_1]$ 次幂）。综合 (55.2)–(55.3)，得
$$
 \boxed{|\operatorname{disc}(1,\zeta,\ldots,\zeta^{N-1})|
       =p^{rN-p^{r-1}}.}
 \tag{55.4}
$$
这个公式只含素数 $p$。由于两个基 $1,\zeta,\ldots,\zeta^{N-1}$ 与 $1,\pi,\ldots,\pi^{N-1}$ 通过整数单位三角变换互换（$\zeta=1+\pi$），它们的迹基判别式也相同。

## 55.3 一般 Eisenstein 局部环的整闭性

上一章素数阶圆分局部论证可以整理成一个不依赖具体多项式系数的引理。

**引理。** 假设代数整数 $\theta$ 的首一最小多项式是关于素数 $p$ 的 Eisenstein 多项式，即
$$
 f(T)=T^N+p(b_{N-1}T^{N-1}+\cdots+b_0),
 \qquad b_i\in\mathbb Z,\quad p\nmid b_0 .
$$
则 $A=\mathbb Z_{(p)}[\theta]$ 是分式域 $\mathbb Q(\theta)$ 中的离散赋值环，$A$ 整闭，$\theta$ 为一致化元，且相应赋值满足 $v_\theta(p)=N$。

**证明。** 首一带余除法与最小多项式不可约给 $A$ 的自由局部系数基 $1,\theta,\ldots,\theta^{N-1}$，以及
$$
 A/pA\simeq\mathbb F_p[T]/T^N .
$$
这个商中的一个元素当且仅当常数项非零时可逆。反向提升：若某个 $x\in A$ 的模 $p$ 像可逆，则 $A$ 上乘以 $x$ 的线性映射的矩阵模 $p$ 可逆，行列式是局部系数环 $\mathbb Z_{(p)}$ 的单位；故原矩阵也有逆，存在 $y\in A$ 使 $xy=1$。所以 $A$ 的元素以基展开时，其常数系数模 $p$ 非零正好是单位判据。

由最小多项式关系，
$$
 \theta^N=-pu,\qquad u=b_0+b_1\theta+\cdots+b_{N-1}\theta^{N-1}.
$$
由于 $p\nmid b_0$，$u$ 是单位，故 $p$ 等于 $\theta^N$ 乘一个单位。而 $A/(\theta)\simeq\mathbb F_p$，由同一单位判据，模 $\theta$ 非零的元素恰为单位。

现在任意非零 $x=\sum_{i=0}^{N-1}a_i\theta^i$，$a_i\in\mathbb Z_{(p)}$。每个非零项可写成 $\theta^{Nv_p(a_i)+i}$ 乘一个局部单位；这些指数模 $N$ 各自属于不同的 $i$，故最小指数 $s$ 唯一取得。提出 $\theta^s$ 后，余因子模 $\theta$ 恰为一个非零余数，于是为单位。故每个非零元素都是一致化元的非负整数次幂乘单位，且指数唯一。分式域中的每个非零元素类似地具有整数幂表示，它在 $A$ 中恰当指数非负。

最后若 $z=\theta^{-s}w$（$s>0$、$w$ 为单位）整于 $A$，代入一个首一多项式后，乘以 $\theta^{sd}$（$d$ 为关系次数），便出现一个单位 $w^d$ 与若干 $\theta$ 的倍数之和为零的等式。在模 $\theta$ 中立即矛盾。故 $A$ 在分式域中整闭，且以上幂指数给出离散赋值，$v_\theta(p)=N$。证毕。

这个引理不要求 $f$ 是圆分多项式；任何满足其条件的首一 Eisenstein 扩张在指定素数处均有相同的局部结构。证明还显示因子 $b_0$ 只需不被 $p$ 整除，并不要求恰等于一。

## 55.4 素数幂圆分域的整数环

**定理。** 对任意素数 $p$ 与整数 $r\ge1$，
$$
 \boxed{\mathcal O_{\mathbb Q(\zeta_{p^r})}
       =\mathbb Z[\zeta_{p^r}],\qquad
 |\operatorname{disc}K|=p^{rN-p^{r-1}},~~N=p^{r-1}(p-1).}
 \tag{55.5}
$$

**证明。** 任取代数整数 $\alpha\in K$，写为 $\sum_{i=0}^{N-1}c_i\pi^i$，$c_i\in\mathbb Q$。由于 $\alpha\pi^j$ 是代数整数，其有理迹都是整数；将各迹组成一个整数向量，使用该基的迹矩阵逆（伴随矩阵除以判别式）表达系数。由 (55.4) 知其行列式的绝对值为 $p^{rN-p^{r-1}}$，所以各 $c_i$ 的最简分母只能含素因子 $p$。

但由 (55.1) 的 Eisenstein 性质和上一节引理，$A=\mathbb Z_{(p)}[\pi]$ 在 $K$ 中整闭。$\alpha$ 整于 $\mathbb Z$，当然也整于 $A$，故 $\alpha\in A$，这意味着同一基下所有系数的分母与 $p$ 互素。两条条件合并，迫使全部 $c_i\in\mathbb Z$。因此 $\alpha\in\mathbb Z[\pi]=\mathbb Z[\zeta]$。反过来，单位根是代数整数，其整数多项式环当然包含于整数环。故幂基是实际整基，式 (55.4) 便成为真实的域判别式绝对值。证毕。

特别地，对 $p=2,r=2$，有 $N=2$、判别式绝对值 $2^{4-2}=4$，域即 $\mathbb Q(i)$，整数环为 $\mathbb Z[i]$。对于 $p=2,r=1$，$N=1$，域为 $\mathbb Q$，指数 $rN-p^{r-1}=0$，判别式为一，公式同样成立。

该论证证明的是素数幂圆分域的全局整数环，并为任意圆分域的整数环构造准备了关键材料：每个不同素数幂的判别式只含该素数，所以在下一章可以用互素判别式的张量整基将这些子域拼接起来。

## 习题

<div data-mb-exercise="ch55-ex01">

取 $p=3,r=2$，写出 $\Phi_9(T)$ 和其平移 $\Phi_9(T+1)$，核对后者为 Eisenstein 多项式。

</div>

<div data-mb-exercise="ch55-ex02">

设 $\zeta_8$ 是一个本原八次单位根。计算 $\Phi_8'(\zeta_8)$ 的形式，并用式 (55.4) 求圆分域的判别式绝对值。

</div>

<div data-mb-exercise="ch55-ex03">

对于素数幂 $m=25$，求圆分域次数、$\zeta_{25}^{5}$ 所生成子域的次数、以及域判别式中素数五的指数。

</div>

<div data-mb-exercise="ch55-ex04">

设 Eisenstein 多项式的次数为四，所对应的素数为三，一致化元为 $\theta$。计算 $x=3\theta+\theta^2+9\theta^3$ 的 $v_\theta$，并判断 $x/3$ 是否属于该局部环。

</div>

<div data-mb-exercise="ch55-ex05">

解释为什么只知道某幂基判别式的绝对值为 $p^a$ 还不能自动证明该幂基是整基。说明本章需用什么额外论证排除其可能的分母。

</div>
