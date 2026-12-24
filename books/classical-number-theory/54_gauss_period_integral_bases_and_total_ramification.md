# 第五十四章　高斯周期整基：圆分子域的实际判别式与素数全分歧

前面已经知道高斯周期给出了素数圆分子域的一组有理基，而且它的判别式具有非常整齐的素数幂形式。上一章提供了缺少的整数环事实：全圆分域的整数环确实由单位根生成，并且可以选择一组被 Galois 群逐个置换的整基。因此对于任意固定子域，只需分析这组整基的不变系数，就能证明高斯周期也构成完整的整基。我们还将利用 $\pi=\zeta-1$ 在素数处的离散赋值，构造一个属于固定子域的一致化元，并从整数环中明确证明有理素数 $p$ 的全分歧。这使之前的基判别式计算成为完整的数域算术结果。

## 54.1 不变整基给出子域整数环

继续设 $K=\mathbb Q(\zeta_p)$，$p$ 为奇素数，$H\le\operatorname{Gal}(K/\mathbb Q)\simeq\mathbb F_p^\times$ 为阶 $k$ 的子群，$L=K^H$，$h=(p-1)/k$。取陪集 $C_i=g^iH$ 及相应高斯周期 $\eta_i$，沿用[第五十二章](52_gauss_periods_subfields_and_discriminant_pairing.md)的所有记号。由[上一章](53_prime_cyclotomic_integer_ring_via_local_uniformizer.md)，
$$
 \mathcal O_K=\mathbb Z[\zeta_p]
 =\bigoplus_{a=1}^{p-1}\mathbb Z\zeta_p^a .
 \tag{54.1}
$$
后一组基之所以是整基，是因为与 $1,\zeta,\ldots,\zeta^{p-2}$ 的整数基互相整系数表达（使用 $\sum_{a=1}^{p-1}\zeta^a=-1$），且维数相同。它的额外优点是 Galois 自同构 $\sigma_b$ 将基元素 $\zeta^a$ 直接送到另一个基元素 $\zeta^{ab}$，不引入任何线性组合。因而可以逐系数地识别不变元。

**定理（周期整基）。** 有
$$
 \boxed{\mathcal O_L
       =\bigoplus_{i=0}^{h-1}\mathbb Z\eta_i.}
 \tag{54.2}
$$

**证明。** 因为整于 $\mathbb Z$ 是同一个代数方程性质，并不依赖元素被放在哪个数域中，所以
$\mathcal O_L=\mathcal O_K\cap L$。现在任取 $\alpha\in\mathcal O_K$，由式 (54.1) 唯一写成
$$
 \alpha=\sum_{a\in\mathbb F_p^\times}c_a\zeta^a,\qquad c_a\in\mathbb Z.
$$
它属于 $L$ 当且仅当对每个 $t\in H$ 都有 $\sigma_t(\alpha)=\alpha$。而
$$
 \sigma_t(\alpha)=\sum_{a\in\mathbb F_p^\times}c_a\zeta^{ta}
 =\sum_{b\in\mathbb F_p^\times}c_{t^{-1}b}\zeta^b.
$$
由整基的线性独立性，固定性恰等价于 $c_b=c_{t^{-1}b}$ 对所有 $b,t$ 成立，即系数在每一个 $H$ 陪集上恒定。因此 $\alpha$ 属于 $L$ 当且仅当它可写成
$$
 \alpha=\sum_{i=0}^{h-1}d_i\sum_{a\in C_i}\zeta^a
        =\sum_{i=0}^{h-1}d_i\eta_i,\qquad d_i\in\mathbb Z.
$$
周期彼此独立（可由第五十二章的迹矩阵或陪集不交直接得出），从而得到 (54.2)。证毕。

这里并没有从周期乘法封闭性直接推断整基，而是先确定全域整数环，再利用 Galois 群在一组整基上的置换作用。这样的论证也解释了为什么素数圆分域特殊：整基恰可以由一阶单位根的非零指数组成并整体保持，而这不应被未经验证地套到其他扩张上。

## 54.2 子域的实际判别式

由式 (54.2)，前面高斯周期基的迹矩阵现在就是整数环整基的迹矩阵。因此上一章的计算可直接读取为数域自身的判别式。具体地，设 $t_0$ 为 $-1$ 所属的陪集下标，
$$
 \operatorname{Tr}_{L/\mathbb Q}(\eta_i\eta_j)
 =p\,\mathbf1_{\{j=i+t_0\}}-k .
$$
令 $P$ 为平移 $i\mapsto i+t_0$ 的置换矩阵，$J$ 为全一矩阵，则迹矩阵为 $pP-kJ$。在常数方向特征值为 $p-kh=1$，在其正交补作用为 $pP$。故其行列式为 $p^{h-1}\det P$：

**推论。** 素数圆分子域的判别式为
$$
 \boxed{\operatorname{disc}(L)=
 \begin{cases}
 p^{h-1},&-1\in H,\\
 (-1)^{h/2}p^{h-1},&-1\notin H .
 \end{cases}}
 \tag{54.3}
$$
后一情形下 $h$ 必为偶数，因为在商循环群中 $-1$ 的像是一个非平凡二阶元素，所以置换 $P$ 是 $h/2$ 对交换的乘积，符号为 $(-1)^{h/2}$。

这个符号也对应域的实性：复共轭在 Galois 群中就是 $\sigma_{-1}$。若 $-1\in H$，它固定 $L$ 的所有元素，因此 $L$ 为全实（$L/\mathbb Q$ 为 Galois，全部实嵌入来自其自同构，均为实值）。若 $-1\notin H$，它在 $L$ 上非平凡，因此没有实嵌入：任何实嵌入由于 $L/\mathbb Q$ 正规其像等于 $L$，将迫使复共轭固定 $L$，矛盾。此时 $h$ 个嵌入组成 $h/2$ 对非实复共轭，判别式符号与公式一致。

不过整基由全部 $h$ 个周期组成，并不意味着任选一个周期的通常幂基 $1,\eta_i,\eta_i^2,\ldots,\eta_i^{h-1}$ 也必然是整基。它虽是有理基（该周期生成全 $L$），其整数张成是否等于整数环还要检查指数。

## 54.3 构造固定子域的一致化元

上一章在
$$
 A=\mathbb Z_{(p)}[\pi],\qquad \pi=\zeta-1
$$
上构造了离散赋值 $v_\pi$，满足 $v_\pi(\pi)=1$、$v_\pi(p)=p-1=kh$，残余域为 $\mathbb F_p$。且 $A$ 是其中赋值非负的全部元素。为研究 $L$ 中的赋值，先考察 Galois 对一致化元的作用。

对 $a\in\{1,\ldots,p-1\}$，
$$
 \frac{\sigma_a(\pi)}{\pi}
 =\frac{\zeta^a-1}{\zeta-1}
 =1+\zeta+\cdots+\zeta^{a-1}
 \equiv a\pmod{\pi A}.
 \tag{54.4}
$$
因为 $a$ 非零模 $p$，该元素是 $A$ 的单位。此式也说明 $\sigma_a$ 保持 $A$ 与其最大理想 $\pi A$（它的逆自同构同样具有此性质），而在残余域上诱导恒等作用，因为残余类恰为常数模 $p$，这些有理常数保持不变。

**引理。** 对所有非零 $x\in L$，$v_\pi(x)$ 必可被 $k$ 整除。

**证明。** 写 $x=\pi^r u$，其中 $r\in\mathbb Z,u\in A^\times$。对每个 $a\in H$，$\sigma_a(x)=x$，故
$$
 \left(\frac{\sigma_a(\pi)}{\pi}\right)^r
                 \frac{\sigma_a(u)}{u}=1.
$$
两个比值都为局部单位，即使 $r$ 为负数也可取其逆。因此模 $\pi A$ 后，由式 (54.4) 和 $\sigma_a$ 在残余域作用平凡，得到 $a^r=1$ 在 $\mathbb F_p^\times$ 内成立。取 $H$ 的阶为 $k$ 的生成元，便知 $k\mid r$。证毕。

定义
$$
 \theta=\prod_{a\in H}(1-\zeta^a)\in L.
 \tag{54.5}
$$
属于 $L$ 是因为每个 $b\in H$ 都置换乘积的因子；而 $\theta$ 又是代数整数。由 (54.4)，每个因子等于 $-\pi$ 乘一个单位，故 $v_\pi(\theta)=k$。结合引理，$L^\times$ 的赋值集合恰为 $k\mathbb Z$，因为所有 $x\in L^\times$ 的赋值被 $k$ 整除，而 $\theta^j$ 的赋值为 $kj$ 对所有整数 $j$ 都能达到。

令 $A_L=A\cap L$，即 $L$ 在 $v_\pi\ge0$ 的部分。对任意非零 $x\in A_L$，写 $v_\pi(x)=kr$，$r\ge0$。则 $u=x/\theta^r$ 属于 $L$ 且赋值为零，所以 $u$ 及其逆都在 $A_L$ 中。故每个非零元是 $\theta^r$ 乘单位，$A_L$ 是离散赋值环，$\theta$ 为其一致化元。由 $v_\pi(p)=kh$，得到
$$
 p=u\theta^h,\qquad u\in A_L^\times .
 \tag{54.6}
$$
残余域依然为 $\mathbb F_p$，因为 $A_L$ 的模 $\theta$ 商可嵌入 $A$ 的模 $\pi$ 商：对 $x\in A_L$，其模 $\pi$ 为零当且仅当 $v_\pi(x)>0$，而赋值是 $k$ 的倍数，这等价于 $x\in\theta A_L$。自同构固定的整数常数的余数已经给出全部 $\mathbb F_p$，所以商确实等于该域。而通过式 (54.1) 的局部系数版本取不变元，还能直接看出
$$
 A_L=\bigoplus_i\mathbb Z_{(p)}\eta_i=\mathbb Z_{(p)}\mathcal O_L.
 \tag{54.7}
$$
这里右端表示将 $\mathcal O_L$ 的元素允许以与 $p$ 互素的整数为分母。

## 54.4 在全局整数环中描述全分歧

式 (54.6) 是局部结论。接下来证明在完整整数环中也得到同样的理想幂等式。首先由 Galois 共轭的陪集分组，
$$
 \operatorname{Norm}_{L/\mathbb Q}(\theta)
 =\prod_{i=0}^{h-1}\prod_{a\in C_i}(1-\zeta^a)
 =\prod_{b\in\mathbb F_p^\times}(1-\zeta^b)
 =\Phi_p(1)=p .
 \tag{54.8}
$$
这是**有符号的范数实际上为正的 $p$**，因为最后一个多项式计算为 $p$。设 $m_\theta$ 为在有理向量空间 $L$ 上乘以 $\theta$ 的线性映射。选周期整基后，因 $\theta\in\mathcal O_L$，其矩阵是整数矩阵，行列式为 $\operatorname{Norm}_{L/\mathbb Q}(\theta)=p$。因此乘法像 $\theta\mathcal O_L$ 在加法格 $\mathcal O_L$ 中的指数为 $p$（可由整数矩阵 Smith 标准形或格指数的行列式公式得到）。所以商环 $\mathcal O_L/(\theta)$ 有恰 $p$ 个元素，且单位元不为零，因而是素域 $\mathbb F_p$。因此 $(\theta)$ 是一个素理想，且位于 $p$ 之上。

进一步由乘法矩阵的逆伴随公式，$p\,m_\theta^{-1}$ 具有整数条目，作用于一表明 $p/\theta\in\mathcal O_L$，故 $\theta^{-1}\in\mathcal O_L[1/p]$。于是
$$
 x=p/\theta^h\in\mathcal O_L[1/p].
$$
但由局部等式 (54.6)，又有 $x\in A_L^\times$，特别 $x\in\mathbb Z_{(p)}\mathcal O_L$。在周期整基中，第一种环的系数分母只能有素因子 $p$，第二种环的系数分母与 $p$ 互素。因此它们交集为 $\mathcal O_L$，故 $x$ 实际上为代数整数。且
$$
 \operatorname{Norm}_{L/\mathbb Q}(x)=\frac{p^h}{p^h}=1,
$$
所以它是全局整数环的单位（乘法矩阵的整数行列式为一，伴随给整数逆）。因此 $p=x\theta^h$ 在全局整数环中也成立，并有
$$
 \boxed{p\mathcal O_L=(\theta)^h,\qquad
        \mathcal O_L/(\theta)\simeq\mathbb F_p.}
 \tag{54.9}
$$
这就是素数 $p$ 在 $L$ 中完全分歧：唯一的上方素理想为 $(\theta)$，分歧指数等于扩张次数 $h$，残余度数等于一。唯一性可以直接从 (54.9) 看出，任意包含 $p$ 的素理想都必须包含 $\theta^h$ 从而包含 $\theta$，而 $(\theta)$ 已为极大理想，不能再有其他上方素理想。

例如 $p=7,h=3,k=2$ 的三次实子域中，若 $\alpha=\zeta+\zeta^{-1}$，则取 $H=\{\pm1\}$，
$$
 \theta=(1-\zeta)(1-\zeta^{-1})=2-\alpha .
$$
前面得到 $\alpha$ 的最小多项式 $T^3+T^2-2T-1$；代 $T=2$ 值为七，这也正是 $\operatorname{Norm}(2-\alpha)$。因此该子域不仅有实际判别式 $49$ 与高斯周期整基，还可明确写出 $7\mathcal O_L=(2-\alpha)^3$（理想等式），完整描述七在这个三次域中的全分歧。

## 习题

<div data-mb-exercise="ch54-ex01">

设 $p=7,h=2$，固定子域是上一章的二次子域。用周期整基定理求其实际域判别式，并给出素数七的分歧指数与残余度数。

</div>

<div data-mb-exercise="ch54-ex02">

对 $p=13,h=3$，求 $k$、实际域判别式及 $\theta$ 的 $v_\pi$。说明该子域中局部赋值为何只能取 $k$ 的整数倍。

</div>

<div data-mb-exercise="ch54-ex03">

证明对于非零 $a\in\{1,\ldots,p-1\}$，$(\zeta^a-1)/(\zeta-1)$ 是 $A$ 中一个单位，且其残余类为 $a$。指出这一事实在不变元的赋值整除性证明中的作用。

</div>

<div data-mb-exercise="ch54-ex04">

取 $p=7,H=\{\pm1\}$。直接计算 $\theta=(1-\zeta)(1-\zeta^{-1})$，并从前章多项式 $T^3+T^2-2T-1$ 核对其范数恰为七。解释为什么 $7\mathcal O_L=(\theta)^3$。

</div>

<div data-mb-exercise="ch54-ex05">

设 $p$ 为奇素数且 $L$ 为其次数二的圆分子域。用群阶奇偶性说明 $L$ 在 $p\equiv1\pmod4$ 时为实二次域，在 $p\equiv3\pmod4$ 时为虚二次域；再给出两种情况的实际判别式。

</div>
