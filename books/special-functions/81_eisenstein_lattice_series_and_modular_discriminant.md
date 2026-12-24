# 第八十一章 Eisenstein 格点级数与模判别式恒等式

上一章通过 eta 乘积建立权12判别式以及 $E_2$ 的非齐次变换律。对于更高偶权，可以直接对二维格点作绝对收敛的倒幂求和；变换律来自整数基底变换，而 Fourier 系数来自一维周期倒幂和。本章将二者连接起来，证明权四、权六 Eisenstein 级数的差幂恒等式 $E_4^3-E_6^2=1728\Delta$。

## 81.1 格点求和与模变换

对于偶整数 $k\ge4$，定义

$$
G_k(\tau)=\sum_{(m,n)\in\mathbb Z^2\setminus\{(0,0)\}}(m\tau+n)^{-k},
\qquad \tau\in\mathbb H.
$$

对任意紧集 $K\subset\mathbb H$，实线性映射 $(m,n)\mapsto m\tau+n$ 的最小伸缩率在 $K$ 上有严格正下界 $c_K$，于是 $|m\tau+n|\ge c_K\sqrt{m^2+n^2}$。二维格点在最大范数半径 $j$ 的外壳上恰有 $8j$ 个点，所以倒 $k$ 次幂和在 $k>2$ 时绝对收敛且在紧集上一致收敛。因此 $G_k$ 全纯。

若 $\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in SL_2(\mathbb Z)$，则

$$
m(\gamma\tau)+n=\frac{(ma+nc)\tau+(mb+nd)}{c\tau+d}.
$$

整数变换 $(m,n)\mapsto(ma+nc,mb+nd)$ 可逆且保留非零格点，由绝对收敛可重排得到 $G_k(\gamma\tau)=(c\tau+d)^k G_k(\tau)$。对于权二的二维格点和，这套绝对收敛及重排论证不能直接应用；这正与上一章的非齐次 $E_2$ 形成对比。

## 81.2 一维周期倒幂和与 Fourier 展开

先证明标准恒等式

$$
\sum_{n\in\mathbb Z}(z+n)^{-2}=\pi^2\csc^2(\pi z),\qquad z\notin\mathbb Z .
$$

左侧在避开整数的紧区间一致收敛，两边皆为周期一的亚纯函数，在每个整数具有同样的双极点主部、无一次极点项。因此差是全纯周期函数。限制 $\operatorname{Re}z\in[0,1]$，当 $|\operatorname{Im}z|=|y|\to\infty$，左侧绝对值由 $\sum_n((n+\operatorname{Re}z)^2+y^2)^{-1}=O(1/|y|)$ 主控（将有限近端项与积分尾界合并），右侧指数趋零。差在其余紧条带部分因全纯性有界，故整个平面有界。Liouville 定理使其为常数，再由远端趋零知常数为零。

当 $\operatorname{Im}z>0$，令 $Q=e^{2\pi iz}$，则由正弦指数表达式，

$$
\pi^2\csc^2(\pi z)=-4\pi^2\frac{Q}{(1-Q)^2}
=(2\pi i)^2\sum_{r\ge1} r Q^r .
$$

两边求 $k-2$ 次导数，因为 $k$ 偶且 $(d/dz)^{k-2}(z+n)^{-2}=(k-1)!(z+n)^{-k}$，得

$$
\sum_{n\in\mathbb Z}(z+n)^{-k}
=\frac{(2\pi i)^k}{(k-1)!}\sum_{r\ge1}r^{k-1}e^{2\pi i r z}.
$$

对 $G_k$ 中 $m=0$ 项求和为 $2\zeta(k)$，$m<0$ 项通过奇偶性与 $m>0$ 合并。于是令 $q=e^{2\pi i\tau}$，得到

$$
G_k(\tau)=2\zeta(k)+\frac{2(2\pi i)^k}{(k-1)!}\sum_{\ell\ge1}\sigma_{k-1}(\ell)q^\ell,
\qquad \sigma_j(\ell)=\sum_{r\mid\ell}r^j.
$$

重排 $m,r$ 合法，因为 $\sum_{r\ge1}r^{k-1}|q|^r/(1-|q|^r)$ 有限。归一化 $E_k=G_k/(2\zeta(k))$ 即为在 $q=0$ 常数项一的权 $k$ 模形式。

从 $z=0$ 两边 Laurent 展开可知 $\zeta(4)=\pi^4/90$、$\zeta(6)=\pi^6/945$：右边 $\pi^2\csc^2(\pi z)=z^{-2}+\pi^2/3+\pi^4 z^2/15+2\pi^6 z^4/189+O(z^6)$（由正弦 Taylor 展开），左边的 $z^2,z^4$ 系数分别是 $6\zeta(4),10\zeta(6)$。代入 Fourier 展开给

$$
E_4=1+240\sum_{\ell\ge1}\sigma_3(\ell)q^\ell,\qquad
E_6=1-504\sum_{\ell\ge1}\sigma_5(\ell)q^\ell.
$$

权六的符号来自 $i^6=-1$，不可与权四混淆。

## 81.3 基本区域与有界不变函数

为证明模形式的恒等式，需要一个简明的唯一性论证。定义区域

$$
\mathcal F=\{\tau\in\mathbb H:|\operatorname{Re}\tau|\le1/2,\ |\tau|\ge1\}.
$$

每个 $\tau$ 的 $SL_2(\mathbb Z)$ 轨道都与 $\mathcal F$ 相交。事实上，在互素整数 $(c,d)$ 中使 $|c\tau+d|$ 取最小值。最小值正且可取，因为非零格点离散，且例如 $(0,1)$ 给候选值一，有限有界区域内只有有限格点。由 Bézout 等式可找 $a,b$ 使 $ad-bc=1$；应用这一矩阵得到轨道内虚部最大的点，因为

$$
\operatorname{Im}(\gamma\tau)=\frac{\operatorname{Im}\tau}{|c\tau+d|^2}.
$$

再用整数平移使实部位于 $[-1/2,1/2]$，不改变虚部。若其模小于一，反演会严格增大虚部，与最大性矛盾，所以新点在 $\mathcal F$ 中。这里 $\mathcal F$ 的边界点可以有多个轨道代表，但不影响覆盖。

如果全纯函数 $H$ 在 $\mathbb H$ 对 $SL_2(\mathbb Z)$ 不变，并且当 $\operatorname{Im}\tau\to\infty$ 时一致地趋于零于 $|\operatorname{Re}\tau|\le1/2$，则 $H\equiv0$。否则某个点的模为正，由轨道覆盖可在 $\mathcal F$ 找到同样值。选足够大的虚部阈值，超过它时 $|H|$ 小于该值的一半。其余截断基本区域是 $\mathbb H$ 内的紧集（虚部至少 $\sqrt3/2$），所以 $|H|$ 的全局最大值在某有限点取得。即使该点在区域边界，它仍是上半平面内部点，最大模原理迫使 $H$ 常数，再由远端趋零矛盾。

## 81.4 模判别式恒等式

由 $E_4=1+240q+O(q^2),E_6=1-504q+O(q^2)$，

$$
E_4^3-E_6^2=(720+1008)q+O(q^2)=1728 q+O(q^2).
$$

第80章的 $\Delta=q+O(q^2)$ 且在 $\mathbb H$ 无零点，故

$$
H(\tau)=\frac{E_4(\tau)^3-E_6(\tau)^2}{\Delta(\tau)}-1728
$$

在 $\mathbb H$ 全纯。分子分母都是权12，故 $H$ 对整数模变换不变；在 $q=0$ 具有 $O(q)$ 的展开，因而在基本区域无穷端一致趋零。由第81.3节，$H\equiv0$，得到

$$
\boxed{E_4^3-E_6^2=1728\Delta.}
$$

这也给出全纯于 $\mathbb H$ 的整数模不变量 $j(\tau)=E_4(\tau)^3/\Delta(\tau)$。它在 $q=0$ 有简单极点（而不是趋零），因此不与第81.3节唯一性结论矛盾。本章没有使用一般模形式维数定理；恒等式只依靠格点和、eta 变换、无零性和基本区域的最大模原理。

## 习题

<div data-mb-exercise="ch81-ex01">

详细证明二维格点级数 $G_k$ 在 $k>2$ 时紧集上一致绝对收敛，并说明为何整数基底变换给模变换律。

</div>
<div data-mb-exercise="ch81-ex02">

从一维周期倒幂和 $\sum_n(z+n)^{-2}=\pi^2\csc^2(\pi z)$ 推导权四的 Fourier 展开，并核对归一化系数240。

</div>
<div data-mb-exercise="ch81-ex03">

设 $\tau=i$ 与 $\rho=e^{2\pi i/3}$。利用整数模变换分别证明 $E_6(i)=0$ 与 $E_4(\rho)=0$，再由判别式恒等式证明另一对应的 Eisenstein 值非零。

</div>
<div data-mb-exercise="ch81-ex04">

计算 $E_4^3-E_6^2$ 的 $q^2$ 系数，与第80章习题得到的 $1728\Delta$ 系数直接核对。

</div>
<div data-mb-exercise="ch81-ex05">

计算 $j(\tau)=E_4^3/\Delta$ 展开的常数项（除去首项 $q^{-1}$），并由基本区域最大模原理证明：两个在 $\mathbb H$ 全纯的模不变量若各自仅在 $q=0$ 有同一个简单极点主项，则它们至多相差一个常数。

</div>

[本章习题解答](SOLUTIONS.md#第八十一章)
