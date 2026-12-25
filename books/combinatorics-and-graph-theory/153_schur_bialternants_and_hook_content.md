# 第一百五十三章　Schur 多项式的交替行列式：让字母逐个靠近一，读出钩含量公式

Jacobi–Trudi 公式把一张半标准表的权重和写成 $h_d$ 的行列式。把这些 $h_d$ 再拆成以单个变量为底的幂，行列式会变成两个交替行列式的商。这样做有一个实际好处：要数 $m$ 种字母的半标准表时，虽不能把所有变量直接代进这个商的分母，却可以沿一条简单的路线取极限，得到一个逐格相乘的公式。

## 153.1 将 $h_d$ 展开成幂的线性组合

固定 $m\ge1$，在有理函数域 $\mathbb Q(x_1,\ldots,x_m)$ 中运算，变量互相独立。记
$$
 D_a=\prod_{b\ne a}(x_a-x_b).
$$
对 $d\ge 1-m$，有
$$
 h_d(x_1,\ldots,x_m)=\sum_{a=1}^m\frac{x_a^{d+m-1}}{D_a}.
 \tag{153.1}
$$
其中对负下标仍按[第 152 章](152_semistandard_tableaux_schur_and_jacobi_trudi.md)约定 $h_d=0$。

**证明。** 对 $d\ge0$，把生成函数拆成部分分式：
$$
 \prod_{a=1}^m(1-x_a t)^{-1}
 =\sum_{a=1}^m\frac{x_a^{m-1}}{D_a}\frac{1}{1-x_a t}.
$$
乘去公共分母后，两边关于 $t$ 的次数至多 $m-1$，并在 $m$ 个不同的点 $t=1/x_a$ 处相等：右侧在该点只剩第 $a$ 项，它恰等于一。故这个分式等式成立，取 $t^d$ 系数得到式 (153.1)。

若 $1-m\le d<0$，设 $j=d+m-1$，于是 $0\le j\le m-2$。用结点 $x_a$ 对多项式 $t^j$ 作 Lagrange 插值：
$$
 t^j=\sum_a x_a^j\frac{\prod_{b\ne a}(t-x_b)}{D_a}.
$$
两边都是次数不超过 $m-1$ 的多项式，且在所有结点相等，故等式成立。比较 $t^{m-1}$ 的系数，左边为零，右边正是式 (153.1) 的和。证毕。

## 153.2 两个交替行列式的商

设形状 $\lambda$ 的行数不超过 $m$，补零到 $\lambda_1,\ldots,\lambda_m$。记
$$
 \Delta(x)=\det(x_j^{\,m-i})_{i,j=1}^m=\prod_{i<j}(x_i-x_j).
$$

**定理（Schur 的双交替行列式公式）。** 有
$$
 s_\lambda(x_1,\ldots,x_m)
 =\frac{\det(x_j^{\,\lambda_i+m-i})_{i,j=1}^m}{\Delta(x)}.
 \tag{153.2}
$$
右式虽然写成商，但作为有理函数等于左边的多项式，所以可用左边延拓到有重复变量的情形。

**证明。** 在 Jacobi–Trudi 行列式中补上零长度的行不会改值：若原有 $r$ 行，则新添的第 $i>r$ 行在前 $r$ 列的项 $h_{j-i}$ 都为零，右下块是对角为一的上三角矩阵。因此可将它写成 $m$ 阶矩阵 $H_{ij}=h_{\lambda_i-i+j}$。这里最小下标不小于 $1-m$，可逐项使用式 (153.1)，得到矩阵乘积
$$
 H=AB,\qquad A_{ia}=x_a^{\lambda_i+m-i},\qquad B_{aj}=x_a^{j-1}/D_a.
$$
$B$ 与 $\lambda$ 无关。令 $\lambda=0$ 时，$H$ 为对角为一的上三角矩阵，$A$ 的行列式为 $\Delta(x)$，故 $\det B=1/\Delta(x)$。对一般形状取行列式即得式 (153.2)。证毕。

## 153.3 同时将字母赋权为一

**定理（钩含量公式）。** 形状 $\lambda$ 用 $1,\ldots,m$ 填出的半标准表数为
$$
 s_\lambda(1^m)
 =\prod_{1\le i<j\le m}\frac{\lambda_i-\lambda_j+j-i}{j-i}
 =\prod_{(i,j)\in\lambda}\frac{m+j-i}{h_{ij}}.
 \tag{153.3}
$$
其中 $m$ 至少是形状的行数，$h_{ij}$ 是[第 149 章](149_standard_young_tableaux_and_hook_lengths.md)的钩长，$1^m$ 表示 $m$ 个一。

**证明。** 取 $x_j=t^{j-1}$，对正实数 $t\ne1$ 代入式 (153.2)。写 $d_i=\lambda_i+m-i$、$e_i=m-i$。分子行列式的第 $i$ 行是以 $t^{d_i}$ 为底的顺次幂，分母同理，因此 Vandermonde 公式给比值
$$
 \prod_{i<j}\frac{t^{d_j}-t^{d_i}}{t^{e_j}-t^{e_i}}.
$$
令 $t\to1$，每个因子可消去一次 $t-1$，极限是 $(d_i-d_j)/(j-i)$；左边是多项式的一次连续代入，趋于 $s_\lambda(1^m)$，得第一个乘积。

第二个等号来自钩长积。第 149 章已证 $\prod h_{ij}=\prod_i d_i!/\prod_{i<j}(d_i-d_j)$，对于补零的行也成立：若末行长度为零，则 $d_m=0$，将它对应的分母因子 $\prod_{i<m}d_i$ 与分子相消，将其余 $d_i!$ 变成 $(d_i-1)!$，恰恢复未补该行的公式，逐个去掉零行即可。又
$$
 \prod_{(i,j)\in\lambda}(m+j-i)=\prod_i\frac{d_i!}{(m-i)!},
 \qquad
 \prod_{i<j}(j-i)=\prod_i(m-i)!.
$$
于是把第一式除以钩长积，得到与第一个乘积同样的值。证毕。

例如 $\lambda=(3,2,1)$、$m=3$ 时，第一种乘积的三个因子都是二，故共有八张半标准表，与第 152 章的行列式计算一致。

## 习题

<div data-mb-exercise="ch153-ex01">

设 $a\ge b\ge0$，在两变量中用式 (153.2) 求 $s_{(a,b)}(x,y)$。将它化为没有分母的和，并用半标准表直接解释各项。

</div>

<div data-mb-exercise="ch153-ex02">

用钩含量公式求形状 $(2,2)$、三种字母时的半标准表数，再用两列可能出现的数字对直接核对。

</div>

<div data-mb-exercise="ch153-ex03">

设 $b$ 为非负整数，把 $\lambda$ 补零到 $m$ 行，然后每个行长都加 $b$，得到形状 $\lambda+(b^m)$。证明
$$
 s_{\lambda+(b^m)}(x_1,\ldots,x_m)
       =(x_1\cdots x_m)^b s_\lambda(x_1,\ldots,x_m).
$$
分别给出行列式和半标准表两种解释。

</div>

<div data-mb-exercise="ch153-ex04">

对一列 $r$ 格，$m\ge r$，用钩含量公式证明 $s_{(1^r)}(1^m)=\binom mr$，再以严格递增列核对。

</div>

<div data-mb-exercise="ch153-ex05">

固定形状 $\lambda$，总格数 $n$。证明 $s_\lambda(1^m)$ 在整数 $m$ 充分大时由一个 $n$ 次多项式给出，首项系数是 $f^\lambda/n!$。再按是否出现重复字母解释这个首项。

</div>
