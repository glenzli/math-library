# 第一百三十七章　Tian–Todorov 递推的收敛控制

第 135 章在紧 Kähler、典范丛全纯平凡的情形证明了形式无障碍：每一阶都能用 $dd^c$ 引理消掉右端。要使这些系数构成真正的局部复结构族，还需把每一阶的求解选择为同一个有界算子，并建立统一的幂级数收敛估计。这里利用上一章的 Sobolev 输入和一个 Catalan 数控制，完成从形式递推到实际变形族的这一步。

## 137.1　固定规范下的同一个求解算子

设 $X$ 满足第 135 章的假设，复维 $n\ge2$，选全纯无零顶次形式 $\Omega$。固定 Kähler 度量并令 $I=I_\Omega$ 为该章的收缩同构。记 $G_{\bar\partial}$ 为普通 $(n-1,2)$ 型形式的 Dolbeault Green 算子，$\Lambda$ 为 Kähler 形式的楔乘伴随。

若 $F$ 为 $\bar\partial$ 闭且 $\partial$ 恰当的 $(n-1,2)$ 形式，其调和投影为零，因为 Kähler 调和形式亦为 $\partial^*$ 闭；并且 $F$ 同时 $\partial$ 闭。第六十八章的 $dd^c$ 引理证明不仅给存在性，还给显式原形式：
$$
                           F=-i\partial\bar\partial
                                              \Lambda G_{\bar\partial} F .
\tag{137.1}
$$
这里使用与第六十八章相同的 Kähler 恒等式及 Green 规范。可再次核对：取 $u=G_{\bar\partial}F$，有 $\partial u=\bar\partial u=0$，所以 $F=\bar\partial\bar\partial^*u$；由 $\bar\partial^*=-i[\Lambda,\partial]$ 得 $\bar\partial^*u=i\partial\Lambda u$，再用 $\bar\partial\partial=-\partial\bar\partial$ 得 (137.1)。

于是对这样的 $F$，令
$$
                                S(F)=-i\partial\Lambda G_{\bar\partial}F .
\tag{137.2}
$$
它为 $(n-1,1)$ 型，满足 $\partial S(F)=0$ 和 $\bar\partial S(F)=-F$。这个算子线性，使用固定度量，不依赖递推的阶数。在任意光滑 $F$ 上 (137.2) 仍定义连续算子，只是上述求解结论需要给出的闭合与恰当条件。

固定整数 $s>n+4$（实维 $2n$）。用上一章的椭圆 Sobolev 估计，$G_{\bar\partial}$ 从 $H^{s-1}$ 到 $H^{s+1}$ 有界，$\Lambda$ 为光滑零阶算子，$\partial$ 将阶数降低一，故 $S:H^{s-1}\to H^s$ 有界。收缩 $I$ 及其逆都是固定光滑的丛同构，在这些有限阶 Sobolev 空间也连续。从而
$$
                       \mathcal P(a,b)=\tfrac12 I^{-1}S(I[a,b])
\tag{137.3}
$$
是 $H^s(\mathfrak g^1)\times H^s(\mathfrak g^1)$ 到 $H^s(\mathfrak g^1)$ 的连续复双线性映射。选 $K>0$，有
$$
                           \|\mathcal P(a,b)\|_s
                                      \le K\|a\|_s\|b\|_s .
\tag{137.4}
$$
这个估计中括号含一次导数，而 Green 和其后的一次导数恰好补回损失的一阶正则性，所以常数不需要逐阶增大。

## 137.2　形式系数的指定及其一致界

为一阶 Kodaira–Spencer 类选择 $I(\alpha)$ 为普通 $(n-1,1)$ 型调和代表（同第 135.3 节）。设 $\mu_1=\alpha$，对每个 $m\ge2$ 定义
$$
                       \mu_m=\sum_{i+j=m}\mathcal P(\mu_i,\mu_j).
\tag{137.5}
$$
这是完全指定的递推；归纳前阶可积性及 $\partial I(\mu_i)=0$，则 $I Q_m$ 是 $\bar\partial$ 闭且 $\partial$ 恰当，$Q_m=\tfrac12\sum[\mu_i,\mu_j]$。由 (137.2)，(137.5) 保证 $d\mu_m=-Q_m$ 和体积形式规范，因此每个系数均与第 135 章的形式证明相容。所有系数是光滑的，因为从光滑 $\alpha$ 出发，括号及椭圆算子保持光滑性。

令 $A=\|\alpha\|_s$，$a_m=\|\mu_m\|_s$。由 (137.4)，
$$
                             a_1=A,\qquad
                            a_m\le K\sum_{i+j=m}a_i a_j .
\tag{137.6}
$$
取非负实数序列 $b_1=A,b_m=K\sum_{i+j=m}b_i b_j$，显然 $a_m\le b_m$。设生成函数 $b(x)=\sum_{m\ge1}b_mx^m$，形式关系为 $b=Ax+Kb^2$；取零常数项的根得到
$$
           b(x)=\frac{1-\sqrt{1-4KAx}}{2K},\qquad
            b_m=C_{m-1}K^{m-1}A^m,\qquad
            C_j=\frac{1}{j+1}\binom{2j}{j}.
\tag{137.7}
$$
后一式由二项级数展开得到，$C_j$ 为 Catalan 数。因为 $\binom{2j}{j}\le 2^{2j}=4^j$，有
$$
                              a_m\le A(4KA)^{m-1}.
\tag{137.8}
$$
若 $A=0$，所有系数为零。否则当 $|t|<1/(4KA)$ 时，$\sum_{m\ge1}|t|^m a_m$ 被收敛的几何级数控制。因此 $\mu(t)=\sum_{m\ge1}t^m\mu_m$ 在 $H^s$ 中绝对收敛，并在参数闭子圆盘上一致收敛，定义复全纯 Banach 值函数。

## 137.3　极限满足真正的可积方程

由于 $d=\bar\partial:H^s\to H^{s-1}$ 连续，而括号是 $H^s\times H^s\to H^{s-1}$ 的连续双线性映射，级数可在 $H^{s-1}$ 中逐项微分（这里是底空间微分 $d$），Cauchy 卷积亦绝对收敛。因此在收敛半径内
$$
              d\mu(t)+\tfrac12[\mu(t),\mu(t)]
                   =\sum_{m\ge1}t^m(d\mu_m+Q_m)=0,
$$
其中 $Q_1=0$。这是实际 Sobolev 等式，不再只是逐阶形式关系。由 $H^s$ 嵌入 $C^{2,\gamma}$（可取某个 $0<\gamma<1$）及 $H^{s-1}$ 的相应连续正则性，亦可将等式理解为经典局部坐标恒等式。缩小参数圆盘使 $\mu(t)$ 的点态范数统一小于 $1$，得到可积殆复结构的实际族。

同样可同时实现一组全局的一阶参数。令 $h$ 在有限维空间 $H^{0,1}(X,T^{1,0}X)$ 中变化，取其唯一对应的普通调和代表之逆像 $\alpha(h)$；这是连续线性映射。给定一个有限维范数，可选 $C$ 使 $\|\alpha(h)\|_s\le C\|h\|$。按 (137.5) 定义 $\mu_m(h)$，它是关于 $h$ 的 $m$ 次齐次多项式（取值于 $H^s$）。由 (137.8)，
$$
                          \|\mu_m(h)\|_s
                              \le C\|h\|(4KC\|h\|)^{m-1}.
$$
故在 $\|h\|<1/(4KC)$ 上总和 $\mu(h)=\sum_m\mu_m(h)$ 正常收敛且复全纯。它满足可积方程、体积规范，且微分 $d\mu|_{h=0}$（此处为参数微分）诱导恒等的一阶上同调类。

## 137.4　从参数族到局部全纯族

以上解关于复参数 $h$ 全纯，这一点足以把各参数的可积结构结合起来。取足够小的参数球 $U$，在光滑乘积 $X\times U$ 上定义 $(0,1)$ 分布，由底空间的 $D_{\bar j}(h)=\partial_{\bar z_j}+\sum_a\mu^a_{\bar j}(h)\partial_{z_a}$ 和参数方向 $\partial_{\bar h_l}$ 张成。它和共轭分布互补，因为底空间图像非退化，而参数方向使用标准复结构。括号检查分三部分：
$$
   [D_{\bar j}(h),D_{\bar k}(h)]=0,\qquad
   [\partial_{\bar h_l},D_{\bar j}(h)]=0,\qquad
   [\partial_{\bar h_l},\partial_{\bar h_m}]=0 .
$$
第一式来自真实可积方程，第二式来自 $\mu(h)$ 的全纯依赖，第三式为参数坐标向量场交换。Sobolev 正则性和 Banach 值全纯依赖保证这些系数具有足够的联合有限正则性（通过向 $C^{2,\gamma}$ 的连续嵌入和内部参数导数估计），故使用有限正则性 Newlander–Nirenberg 定理，可以得到乘积上的实际复结构。这里使用的是能够处理 $C^{2,\gamma}$ 复结构的版本作为外部输入。投影 $X\times U\to U$ 保持 $(0,1)$ 方向，因此在新的复结构中为全纯映射，底层投影是满秩次浸入且因 $X$ 紧而为适当映射。这构造了实实在在的局部全纯变形族，其一阶参数空间正是给定的 Kodaira–Spencer 空间。

这一步证明了前章形式解的解析存在性，并给出了完整一阶参数的局部族。若进一步要断言任意小变形都由该族在某种唯一或半普适意义下参数化，还需建立上一章指出的规范截面、局部等价与自同构理论。这里将收敛存在性与这一更强的模空间论断严格区分。

## 习题

<div data-mb-exercise="ch137-ex01">

**练习 137.1。** 从第 136.1 节的 Sobolev 砖块估计出发，逐个说明 (137.3) 中括号、收缩、Green、$\Lambda$、$\partial$ 与逆收缩如何作用于阶数，验证最终不损失 $H^s$ 正则性。

</div>

<div data-mb-exercise="ch137-ex02">

**练习 137.2。** 设 $A=2,K=1/3$，用递推 $b_1=A,b_m=K\sum_{i+j=m}b_i b_j$ 算出 $b_2,b_3,b_4$，核对 Catalan 公式，并给出 (137.8) 保证的收敛半径。

</div>

<div data-mb-exercise="ch137-ex03">

**练习 137.3。** 由 (137.8) 给出 $\|\mu(t)\|_s$ 的显式上界；若嵌入 $\|\nu\|_{C^0}\le C_0\|\nu\|_s$，求一个保证图像点态非退化的参数范围。

</div>

<div data-mb-exercise="ch137-ex04">

**练习 137.4。** 证明 (137.5) 中 $\mu_m(h)$ 是 $m$ 次齐次多项式，并解释其和在小参数球内全纯以及为何诱导恒等的 Kodaira–Spencer 参数微分。

</div>

<div data-mb-exercise="ch137-ex05">

**练习 137.5。** 证明给定 $C^{2,\gamma}$ 的底空间 Beltrami 系数 $\mu(h)$ 随参数 $h$ 全纯且逐参数满足可积方程时，第 137.4 节的总空间分布可积；解释其中参数反全纯方向的括号条件为何不可省略。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十七章)
