# 第七十四章　去掉行数限制：双边移位算子的离散 Bessel 投影核

有限行条件下的 Plancherel 粒子过程已经是一个正交投影点过程，其列空间由若干阶乘序列张成。若行数上界趋于无穷，Gram 矩阵的维数也趋于无穷，直接求逆并不容易。但这些列向量其实来自同一个双边移位算子的指数作用在所有负整数位置上。利用移位与其伴随可交换，可以将非酉指数作用的闭子空间换成一个酉指数作用的闭子空间，从而完全避免无穷 Gram 矩阵求逆。这个酉算子的矩阵元素正是普通 Bessel 函数，给出没有行数限制的 Poisson 化 Plancherel 粒子过程的精确核。

## 74.1 有限秩投影的强算子极限

固定 $t>0$。令 $\mathcal H=\ell^2(\mathbb Z)$，标准正交基为 $(e_x)_{x\in\mathbb Z}$，定义双边移位算子
$$
 S e_x=e_{x+1},\qquad S^*e_x=e_{x-1}.
$$
它是酉算子，$SS^*=S^*S=I$。算子指数
$$
 e^{tS}=\sum_{k\ge0}\frac{t^k S^k}{k!}
$$
按算子范数绝对收敛，且逆算子为 $e^{-tS}$。作用在负位置的基向量上，
$$
 e^{tS}e_{-j}=\sum_{k\ge0}\frac{t^k}{k!}e_{k-j},
 \qquad j\ge1.
$$
其第 $x$ 个坐标正是[前两章的有限行矩阵](73_finite_row_plancherel_projection_determinantal_process.md)中的 $A(x,j)$。若记
$$
 \mathcal H_-^{(\ell)}=\operatorname{span}\{e_{-1},\ldots,e_{-\ell}\},
 \qquad
 \mathcal H_-=\overline{\bigcup_{\ell\ge1}\mathcal H_-^{(\ell)}},
$$
则有限行核 $K_\ell$ 是到子空间 $e^{tS}\mathcal H_-^{(\ell)}$ 的正交投影。

这些子空间递增。由于 $e^{tS}$ 为有界可逆算子，$e^{tS}\mathcal H_-$ 是闭子空间，而且有限子空间的并在其中稠密。一般地，若闭子空间 $M_\ell$ 递增且其并的闭包为 $M$，则对应正交投影 $P_\ell$ 强收敛到 $P_M$：在 $M^\perp$ 上所有投影为零，在并的任一元素上最终恒等，对 $M$ 中一般元素用并中元素逼近及投影范数至多一即可。因此 $K_\ell$ 强收敛到 $e^{tS}\mathcal H_-$ 的正交投影，记为 $K_t$。

## 74.2 用酉指数把列空间正交化

令
$$
 U_t=e^{t(S-S^*)}.
$$
$S-S^*$ 的伴随为其负，所以 $U_t$ 是酉算子。由于 $S$ 与 $S^*$ 可交换，算子指数的乘法恒等式给
$$
 e^{tS}=U_t e^{tS^*}.
$$
而 $S^*$ 将 $\mathcal H_-$ 映到自身，因而 $e^{tS^*}$ 所有幂级数项都保持 $\mathcal H_-$；其逆 $e^{-tS^*}$ 同样保持该子空间。这说明
$$
 e^{tS^*}\mathcal H_-=\mathcal H_-,
 \qquad e^{tS}\mathcal H_-=U_t\mathcal H_- .
$$
所以如果 $P_-$ 是到负整数坐标空间 $\mathcal H_-$ 的正交投影，则
$$
 K_t=U_t P_-U_t^*.
$$
这里没有求逆一个无穷 Gram 矩阵；酉分解直接写出了同一极限闭子空间的正交投影。

对整数 $m$ 定义 $J_m(2t)$ 为 Laurent 级数的系数：
$$
 e^{t(z-z^{-1})}=\sum_{m\in\mathbb Z}J_m(2t)z^m.
$$
这是普通第一类 Bessel 函数的系数定义。它在任意固定圆周上绝对一致收敛，由两个指数级数乘积直接可见。例如对 $m\ge0$，
$$
 J_m(2t)=\sum_{k\ge0}
              \frac{(-1)^kt^{m+2k}}{k!(m+k)!},
 \qquad J_{-m}(2t)=(-1)^mJ_m(2t).
$$
将 $z$、$z^{-1}$ 分别替换为可交换的 $S,S^*$，或直接展开酉指数的两因子 $e^{tS}e^{-tS^*}$，得到
$$
 \langle e_x,U_t e_y\rangle=J_{x-y}(2t).
$$
于是极限投影的矩阵元素为
$$
 \boxed{\displaystyle
 K_t(x,y)=\sum_{j=1}^\infty J_{x+j}(2t)J_{y+j}(2t).}
$$
Bessel 系数在这个实参数下为实数。由于 $U_t$ 的每行平方和为一，右边级数由 Cauchy–Schwarz 绝对收敛。这个核称为离散 Bessel 核；这里我们直接从有限行的 Gram 投影获得了它，不需要预先假定一个无穷行列式过程存在。

## 74.3 无条件 Plancherel 粒子过程的相关函数

对任意有限杨图，令其无穷位置集合为
$$
 X(\lambda)=\{\lambda_i-i:i\ge1\},
$$
规定缺失行的长度为零。这个集合在负整数方向最终含有所有足够小的整数，在正方向只含有限个位置。最大位置恒为 $\lambda_1-1$（空图时为负一）。

记 $E_\ell=\{\ell(\lambda)\le\ell\}$。在 Poisson 化 Plancherel 分布中，每个样本都是有限杨图，因此 $E_\ell$ 递增且其概率趋于一。给定 $E_\ell$，前 $\ell$ 个位置恰服从有限行条件粒子过程 $X_\ell$，而余下位置恒为 $-\ell-1,-\ell-2,\ldots$。

若 $F\subset\mathbb Z$ 是固定的有限位置集合，对充分大的 $\ell$，它的所有点都至少为 $-\ell$。此时在 $E_\ell$ 下，事件 $F\subseteq X(\lambda)$ 等价于 $F\subseteq X_\ell$。由条件概率极限与有限行的相关公式，
$$
 \mathbb P_t(F\subseteq X(\lambda))
 =\lim_{\ell\to\infty}\mathbb P_t(F\subseteq X(\lambda)\mid E_\ell)
 =\lim_{\ell\to\infty}\det K_\ell[F,F].
$$
因 $K_\ell$ 强收敛到 $K_t$，对每对固定坐标向量其矩阵元素收敛，于是有限行列式的连续性给
$$
 \boxed{\displaystyle
 \mathbb P_t(F\subseteq X(\lambda))=\det K_t[F,F].}
$$
这已经证明了无条件 Poisson 化 Plancherel 粒子过程的全部有限包含相关函数。特别地，每个固定位置 $x$ 的占用概率就是 $K_t(x,x)$。

要区分这一极限与有限行核：$K_\ell$ 是有限秩投影，而 $K_t$ 是到 $U_t\mathcal H_-$ 的无穷秩投影；它不具有有限总迹，也不表示全体粒子总数具有有限期望。下一章只需考察正方向的尾部粒子数，并将利用 Bessel 系数的圆周估计直接证明其期望很小。

## 习题

<div data-mb-exercise="ch74-ex01">

证明 $e^{tS}e_{-j}$ 的第 $x$ 个坐标正是有限行矩阵的对应条目，并说明有限行列空间为何随 $\ell$ 递增。

</div>

<div data-mb-exercise="ch74-ex02">

设两个闭子空间序列递增且其并的闭包为 $M$。直接证明到这些子空间的正交投影强收敛到 $M$ 的投影，要求明确说明对 $M^\perp$ 和 $M$ 中一般元素的处理。

</div>

<div data-mb-exercise="ch74-ex03">

证明 $U_t=e^{t(S-S^*)}$ 为酉算子，说明 $e^{tS^*}$ 将 $\mathcal H_-$ 满射至自身，并推导 $e^{tS}\mathcal H_-=U_t\mathcal H_-$。

</div>

<div data-mb-exercise="ch74-ex04">

由 Laurent 系数的定义证明 $J_{-m}(2t)=(-1)^mJ_m(2t)$（$m\ge0$），并计算 $J_0(2t),J_1(2t)$ 的最低三个非零幂级数项。

</div>

<div data-mb-exercise="ch74-ex05">

令 $t=0$，写出投影 $K_0=P_-$ 的矩阵元素，核对这时粒子集合确实是空杨图的位置集合。再说明为什么无穷秩并不影响固定有限位置集的相关行列式。

</div>
