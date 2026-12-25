# 第三十六章　全纯凸包能带走多少 Cauchy 余量

[第六章](06_holomorphic_hulls_and_domains_of_holomorphy.md)用所有全纯函数的取值大小划出凸包。这里还可以测试它们的导数，因为每个导数本身也是全纯函数。于是紧集附近的一圈 Cauchy 积分，不但能限制紧集上的导数，还能限制凸包上每一点的整个 Taylor 级数。若凸包走得离边界太近，级数就会在原本的定义域外仍然收敛。

## 36.1　从函数值的不等式得到 Taylor 半径

设 $n\ge1$，$D\subset\mathbb C^n$ 为非空连通开集，$K\subset D$ 为非空紧集，$\widehat K_D$ 为第六章的全纯凸包。用 $\|z\|_\infty=\max_j|z_j|$，记
$$
 \Delta(p,r)=\{z:\|z-p\|_\infty<r\},\qquad
 d_D(z)=\inf_{b\notin D}\|z-b\|_\infty,\qquad
 d_D(K)=\inf_{z\in K}d_D(z).
$$
对 $D=\mathbb C^n$，约定这些距离为 $+\infty$；否则 $d_D$ 是有限的、$1$-Lipschitz 的（对每个 $b$ 用三角不等式再取下确界），且 $d_D(K)>0$。对 $0<r<d_D(K)$，令
$$
 K_r=\bigcup_{a\in K}\overline{\Delta(a,r)}.
$$
它是 $K$ 与闭多圆盘的和，因而紧，而半径条件保证 $K_r\subset D$。对任意紧集 $E\subset D$，记 $\|f\|_E=\max_E |f|$。

**命题 36.1（凸包处的 Cauchy 估计）。** 对任意 $p\in\widehat K_D$、$f\in\mathcal O(D)$ 与非负整数多重指标 $\alpha=(\alpha_1,\ldots,\alpha_n)$，有
$$
 \left|\frac{\partial^\alpha f(p)}{\alpha!}\right|
 \le r^{-|\alpha|}\,\|f\|_{K_r},\qquad
 |\alpha|=\sum_j\alpha_j,\quad \alpha!=\prod_j\alpha_j!.
\tag{36.1}
$$
在 $p$ 的 Taylor 级数因而在 $\Delta(p,r)$ 上全纯收敛，与原 $f$ 在 $p$ 的小邻域相等。

**证明。** 对 $a\in K$，半径 $r$ 的闭多圆盘在 $D$ 内，用[第四章](04_cauchy_estimates_on_polydiscs.md)的多变量 Cauchy 估计得到 (36.1) 在 $a$ 处成立。由于 $\partial^\alpha f$ 是整个 $D$ 上的全纯函数，凸包定义把估计从 $K$ 传到 $p$。令 $0\le s<r$。在 $\|z-p\|_\infty\le s$ 上，Taylor 级数的各项的绝对值之和被
$$
 \|f\|_{K_r}\sum_{\alpha\in\mathbb Z_{\ge0}^n}(s/r)^{|\alpha|}
 =\|f\|_{K_r}(1-s/r)^{-n}
\tag{36.2}
$$
控制，右边是 $n$ 个几何级数之积。因此级数局部一致收敛且全纯；在原域内 $p$ 的小多圆盘上它是普通 Taylor 展开，和 $f$ 相等。$\square$

注意这里用的是 $\partial^\alpha f$ 在 $D$ 全纯，而不是说单独从某个点上的函数值能估计导数。估计首先在一族闭多圆盘上成立，凸包的不等式只负责移送其中心。

## 36.2　消去估计中的额外乘数

记 $C$ 为 $\Delta(p,r)\cap D$ 中含 $p$ 的连通分支。Taylor 和在 $C$ 上等于 $f$，因为 $C$ 连通且二者已经在 $p$ 附近相等。式 (36.2) 在 $C$ 上给出估计，但带有额外因子，不能直接认定 $C$ 也落入全纯凸包。对每个正整数 $k$ 把同样论证应用于全纯函数 $f^k$。对任意 $q\in C$ 取 $\|q-p\|_\infty<s<r$，就有
$$
 |f(q)|^k\le (1-s/r)^{-n}\|f^k\|_{K_r}
            =(1-s/r)^{-n}\|f\|_{K_r}^{\,k}.
$$
取 $k$ 次方根再让 $k\to\infty$，得到 $|f(q)|\le\|f\|_{K_r}$。这对所有 $f$ 同时成立，故
$$
 C\subset\widehat{K_r}_D.
\tag{36.3}
$$
这一步只把凸包内的一个连通片纳入更厚的紧集凸包，不声称 $\Delta(p,r)$ 本身已经包含在 $D$ 中。

## 36.3　两个条件各自都能保护边界距离

**定理 36.2。** 设 $D\ne\mathbb C^n$。以下每一个条件都能推出：对任意非空紧 $K\subset D$，
$$
 \inf_{p\in\widehat K_D}d_D(p)=d_D(K).
\tag{36.4}
$$

1. $D$ 是全纯凸的。
2. $D$ 是第六章定义的全纯域，即存在一个 $f\in\mathcal O(D)$，无法在任何不包含于 $D$ 的域上从非空开片延拓。

特别地，条件 2 蕴含条件 1。

**证明。** 因 $K\subset\widehat K_D$，只需证每个 $p\in\widehat K_D$ 都有 $d_D(p)\ge d_D(K)$。反之，取 $d_D(p)<r<d_D(K)$，则 $\Delta(p,r)$ 有一个点 $b\notin D$。若条件 1 成立，从 $p$ 向 $b$ 走直线段，首次离开 $D$ 之前的点都在 $C$ 中。由 (36.3)，这些点落在 $\widehat{K_r}_D$，却逼近 $\mathbb C^n\setminus D$ 中的首次出界点。这与 $\widehat{K_r}_D$ 是 $D$ 内的紧集矛盾。若条件 2 成立，把命题 36.1 用于见证函数 $f$，即在不包含于 $D$ 的连通多圆盘 $\Delta(p,r)$ 上给出全纯延拓，并在 $p$ 的邻域相等，也矛盾。

再用坐标函数作为凸包的测试函数，$\widehat K_D$ 在每个坐标上都有界，且它由闭不等式给出，在 $D$ 内相对闭。若 (36.4) 成立，凸包的任意环境极限与 $D$ 的补集至少相距 $d_D(K)>0$，所以极限仍在 $D$，进而仍在凸包内。于是凸包在 $\mathbb C^n$ 中闭且有界，确为 $D$ 内的紧集。整个 $\mathbb C^n$ 的情形，坐标有界与闭性已直接给出全纯凸性。$\square$

例如在去心双圆盘 $D=\Delta(0,1)\setminus\{0\}$，若 $0<a<1$ 并取 $K=\{|z_1|=|z_2|=a\}$，每个全纯函数可按第三十五章补原点。对延拓后的函数逐坐标用最大模原理，得到 $\widehat K_D=\{0<\|z\|_\infty\le a\}$，反包含由坐标函数检验。因而 $K$ 与补集隔着正距离，而凸包可贴到原点。这既看出 $D$ 不是全纯凸域，也看出障碍在删去的点，而不在所选环面的外侧。

## 习题

<div data-mb-exercise="ch36-ex01">

**练习 36.1。** 若 $D$ 是真子域，证明对 $0<r<d_D(K)$ 有 $d_D(K_r)=d_D(K)-r$。解释为什么一般不能把闭多圆盘半径选为恰好 $d_D(K)$。

</div>

<div data-mb-exercise="ch36-ex02">

**练习 36.2。** 把 $K_r$ 换成 $K+\prod_{j=1}^n\{|w_j|\le r_j\}\subset D$，其中每个 $r_j>0$。写出 (36.1) 的各向异性形式，并在 $|z_j-p_j|\le s_j<r_j$ 上给出类似 (36.2) 的级数界。

</div>

<div data-mb-exercise="ch36-ex03">

**练习 36.3。** 在整个 $\mathbb C^n$ 中，证明用所有整函数定义的全纯凸包，等于只用多项式定义的凸包。提示：在同时包含 $K$ 和给定测试点的大闭多圆盘上一致逼近整函数。

</div>

<div data-mb-exercise="ch36-ex04">

**练习 36.4。** 在上述去心双圆盘例子中计算 $d_D(z)$ 与 $d_D(K)$，再验证 $\widehat K_D$ 的距离下界恰为零。区分凸包逼近原点和凸包直接含原点这两件事。

</div>

<div data-mb-exercise="ch36-ex05">

**练习 36.5。** 设 $D$ 全纯凸，$0<s<r<d_D(K)$。证明 $\widehat K_D+\overline{\Delta(0,s)}\subset\widehat{K_r}_D$。说明在这道题里哪里用到了全纯凸性，而不是单纯的凸包定义。

</div>

[本章习题解答](SOLUTIONS.md#第三十六章)
