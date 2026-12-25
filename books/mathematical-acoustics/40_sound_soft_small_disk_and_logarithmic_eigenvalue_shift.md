# 第四十章　圆形声腔中央挖掉一点，为什么有的频率比想象中变得多

前两章连续挪动原来的圆形边界，用形状导数比较同频振型。现在外壁保持不动，而在圆心放入一个必须让声压为零的很小的障碍。挖去的面积只按半径平方变化，但原来的轴对称模在圆心不为零，就得在小边界外重新把声压拉到零。这份代价可能大得多。环形腔的根方程可以直接给出答案，并说明本来在中心就消失的角向模为什么更不敏感。

## 40.1　一旦移走原点，第二支径向解就不能扔掉

令 $R>0$，外圆边界取声软条件（Dirichlet），在 $r=\epsilon R$ 处再加同样的条件，$0<\epsilon<1$。研究圆环 $\epsilon R<r<R$ 上的 $-\Delta u=\lambda u$；若均匀介质的声速为 $c$，对应角频率 $\omega=c\sqrt\lambda$。按角向波数 $m=0,1,2,\ldots$ 分离，记 $z=R\sqrt\lambda$。无孔圆盘在原点只允许正则支 $J_m(zr/R)$，所以本征根为 $j=j_{m,n}$，即 $J_m$ 的第 $n$ 个正零点。圆环上原点不在定义域中，两支径向解 $J_m,Y_m$ 都可用。

令 $s=\epsilon z$。内外壁都为零给出
$$
       J_m(z)Y_m(s)-Y_m(z)J_m(s)=0 .
\tag{40.1}
$$
由于 $z$ 取在固定正根 $j$ 的邻域内，$\epsilon$ 足够小时 $Y_m(s)$ 不为零，可以写成 $J_m(z)=d_m(\epsilon z)Y_m(z)$，其中 $d_m=J_m/Y_m$。从 [Bessel 函数的小参数行为](https://dlmf.nist.gov/10.7) 有
$$
  d_0(s)\sim-\frac{\pi}{2|\log s|},\qquad
  d_m(s)\sim-\frac{\pi}{m!(m-1)!}\left(\frac s2\right)^{2m}\quad(m\ge1).
\tag{40.2}
$$
这里取 $n,m$ 固定，不假定该展开可对任意高频模态一致使用。

## 40.2　用一个简单根和 Wronskian 追出位移系数

**定理 40.1（同心声软小孔造成的谱移）。** 对固定 $m,n$，令 $\lambda_0=j^2/R^2$ 是无孔模态的特征值。圆环相应的局部根给特征值 $\lambda_\epsilon$，且
$$
 \lambda_\epsilon-\lambda_0\sim
 \begin{cases}
 \displaystyle\frac{2}{R^2J_0'(j)^2|\log\epsilon|},&m=0,\\[3mm]
 \displaystyle\frac{4(j/2)^{2m}}{R^2J_m'(j)^2 m!(m-1)!}\,
                 \epsilon^{2m},&m\ge1.
 \end{cases}
\tag{40.3}
$$
对 $m\ge1$，同一径向根的正弦与余弦两个角向模式仍同频，保持圆对称的孔不会使它们发生分裂。

**证明。** 简单性来自常微分方程的唯一性：若 $J_m(j)=J_m'(j)=0$，该非零解便要恒为零。[Wronskian 恒等式](https://dlmf.nist.gov/10.5) 给
$$
       J_m(s)Y_m'(s)-J'_m(s)Y_m(s)=\frac{2}{\pi s},\qquad
       \frac{Y_m(j)}{J_m'(j)}=-\frac{2}{\pi j J_m'(j)^2}.
\tag{40.4}
$$
在 $j$ 的一个小闭邻域上，$J_m(z)-d_m(\epsilon z)Y_m(z)$ 及其一阶导数一致收敛到 $J_m$ 及其导数。对导数用 $d_m'(s)=-2/(\pi sY_m(s)^2)$ 与 (40.2) 对应的 $Y_m$ 小参数式即可。于是保持端点的异号及局部严格单调，邻域内有唯一零点 $z_\epsilon\to j$。对这一方程从 $j$ 到 $z_\epsilon$ 用中值定理，
$$
    z_\epsilon-j=\frac{Y_m(j)}{J_m'(j)}d_m(\epsilon j)(1+o(1)).
\tag{40.5}
$$
再用 $\lambda_\epsilon-\lambda_0=(z_\epsilon-j)(z_\epsilon+j)/R^2$，代入 (40.2)–(40.4) 即得 (40.3)。圆环仍保留旋转对称，径向方程只依赖 $m^2$，故不会区分两个实角向振型。$\square$

## 40.3　轴对称模的首项对应一份拉到零的能量代价

令圆盘轴对称模归一化为 $\|u_0\|_{L^2}=1$，可取
$$
                 u_0(0)^2=\frac{1}{\pi R^2 J_0'(j)^2}.
$$
这是用第三十六章的径向归一积分，再乘整个圆周的角向因子 $2\pi$。另一方面，在同一圆环内将内壁值规定为一、外壁规定为零，最小 Dirichlet 能量达到于径向调和函数
$$
            p(r)=\frac{\log(R/r)}{|\log\epsilon|},\qquad
                 \int_{\epsilon R<|x|<R}|\nabla p|^2\,dx
                      =\frac{2\pi}{|\log\epsilon|}.
$$
这个能量称为内圆相对外边界的容量。于是 (40.3) 的轴对称首项是容量乘 $|u_0(0)|^2$。对 $m\ge1$，原来的模态在中心按 $r^m$ 消失，轴对称的对数首项不出现；实际还需由 (40.1) 计算弱得多的位移。一般区域小孔的容量型谱移可参见 [Flucher 的分析](https://doi.org/10.1006/jmaa.1995.1228)；本章的显式系数只在同心圆环模型内导出，不把它无条件推广给任意孔位。

## 习题

<div data-mb-exercise="ch40-ex01">

**40.1　圆环里为何要保留两份径向基函数。** 分别写内外两个 Dirichlet 条件，导出 (40.1)，并说明不挖孔和挖孔后选择径向解时，原点的要求发生了什么变化。

</div>

<div data-mb-exercise="ch40-ex02">

**40.2　一圈振型和两圈振型的系数。** 把 (40.3) 分别简化到 $m=1$ 与 $m=2$；写出系数、幂次及正号的来源。

</div>

<div data-mb-exercise="ch40-ex03">

**40.3　不用 Bessel 函数算容量。** 对圆环上内边界值一、外边界值零的试函数，先作角向平均，再用带权 Cauchy–Schwarz 证明 Dirichlet 能量下界 $2\pi/|\log\epsilon|$，并给达到下界的函数。

</div>

<div data-mb-exercise="ch40-ex04">

**40.4　孔半径缩到原来所用小参数的平方。** 将半径从 $\epsilon R$ 改为 $\epsilon^2 R$。分别比较 $m=0$ 和 $m\ge1$ 模态的特征值位移比例，并解释为何不能按挖去面积的比例估算轴对称位移。

</div>

<div data-mb-exercise="ch40-ex05">

**40.5　从变分看正号。** 不用 (40.3) 的系数，证明在圆盘内挖去 Dirichlet 孔时，以同一角向次数排序的 Dirichlet 本征值不会降低。说明这种论证能否原样用于刚性孔壁。

</div>

[查看习题解答](SOLUTIONS.md#第四十章)
