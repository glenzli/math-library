# 第二十三章　一对相容括号何时会把坐标分成独立的平面

上章的例子把每一对坐标分开：一个模式的系数不会随着另一个模式的位置改变。但如果最初只给出两个相容的 Poisson 括号，未必有现成的坐标可以看见这种分离。第一个括号非退化时，可以用它把同一个余向量对应的两种速度进行比较，得到一个切空间上的递推算子。相容性会消去这个算子在 Lie 括号中的偏差。当实特征值彼此分开、每个方向块恰为二维时，这个偏差为零足以让我们逐块构造共同坐标。

## 23.1 从两个锚的相容得到零挠率

沿用锚 $\rho_a=\pi_a^\sharp$。设 $\rho_0$ 非退化，即为丛同构；对应的辛形式 $\omega_0$ 按第二章约定满足 $\iota_{\rho_0\alpha}\omega_0=-\alpha$。定义速度间的比较
$$
N=\rho_1\rho_0^{-1}:TM\longrightarrow TM .
$$
由于 $\pi_1$ 反对称，$N$ 相对于 $\omega_0$ 自伴。事实上，任意 $X,Y$ 写成 $X=\rho_0\alpha,Y=\rho_0\beta$ 后，
$$
\omega_0(NX,Y)=\beta(\rho_1\alpha)=\pi_1(\alpha,\beta)
=-\alpha(\rho_1\beta)=\omega_0(X,NY).
\tag{23.1}
$$
这不是关于正定内积的自伴，更不预设 $N$ 一定有实特征值或能对角化。

对切丛上的算子定义 Nijenhuis 挠率
$$
T_N(X,Y)=[NX,NY]-N([NX,Y]+[X,NY])+N^2[X,Y].
\tag{23.2}
$$
按向量场括号的乘积法则，例如把 $X$ 换成 $fX$，所有含 $Y(f)$ 或 $NY(f)$ 的项两两抵消，故（23.2）对 $X$ 光滑函数线性；反对称性说明它也对 $Y$ 线性。所以挠率确实是一个张量。

**命题 23.1（相容且首锚可逆必给零挠率）。** 若 $\pi_0,\pi_1$ 相容，则 $T_N=0$。

**证明。** 第六章余切丛的括号为
$$
[\alpha,\beta]_a=\mathcal L_{\rho_a\alpha}\beta-\mathcal L_{\rho_a\beta}\alpha
   -d\big(\pi_a(\alpha,\beta)\big).
$$
它对 Poisson 双向量线性，而且锚相容性给 $[\rho_a\alpha,\rho_a\beta]=\rho_a[\alpha,\beta]_a$。把这条等式用于 $\pi_0+s\pi_1$，取一次项得到
$$
[\rho_0\alpha,\rho_1\beta]+[\rho_1\alpha,\rho_0\beta]
=\rho_0[\alpha,\beta]_1+\rho_1[\alpha,\beta]_0.
\tag{23.3}
$$
任取 $X=\rho_0\alpha,Y=\rho_0\beta$，用（23.3）及两种原来的锚等式计算（23.2），得到
$$
T_N(X,Y)
=\rho_1[\alpha,\beta]_1
 -N\rho_0[\alpha,\beta]_1
 -N\rho_1[\alpha,\beta]_0
 +N^2\rho_0[\alpha,\beta]_0=0 .
$$
前两项由 $N\rho_0=\rho_1$ 消去，后两项再用同一恒等式消去。这个结论正用到了两种不同锚之间的混合项，不只用了它们各自的 Poisson 性。

## 23.2 简单分离的实谱给出共同坐标

**命题 23.2（二维特征块上的局部规范形）。** 设 $M$ 维数为 $2d$，上面两种括号相容且 $\rho_0$ 非退化。在一个邻域内，假设 $N$ 有 $d$ 个两两不同的光滑实特征值 $\lambda_1,\ldots,\lambda_d$，对应特征子丛 $E_j$ 均为秩二，且切丛为其直和。那么每个点附近有坐标对 $(q_j,p_j)$，使
$$
\pi_0=\sum_j\partial_{q_j}\wedge\partial_{p_j},\qquad
\pi_1=\sum_j \lambda_j(q_j,p_j)\,\partial_{q_j}\wedge\partial_{p_j}.
\tag{23.4}
$$
若 $d\lambda_j$ 在该点不为零，则可让该对里的 $q_j=\lambda_j$。

**证明。** 取局部特征场 $X\in E_i,Y\in E_j$，展开（23.2）中的四个括号，整理得
$$
0=(N-\lambda_i\,\mathrm{Id})(N-\lambda_j\,\mathrm{Id})[X,Y]
 +(\lambda_i-\lambda_j)\big(X(\lambda_j)Y+Y(\lambda_i)X\big).
\tag{23.5}
$$
若 $i=j$，第一项在其他子丛上可逆，故 $[X,Y]\in E_i$。若 $i\ne j$，向 $E_i$ 与 $E_j$ 投影时，第一项消失；可分别取非零的 $X,Y$，由此得 $Y(\lambda_i)=X(\lambda_j)=0$。再向其他块投影，得 $[X,Y]\in E_i\oplus E_j$。于是每个补分布 $F_i=\bigoplus_{j\ne i}E_j$ 都闭于 Lie 括号，且 $\lambda_i$ 沿该分布不变。

由 Frobenius 定理，局部取两个函数 $(u_i,v_i)$，合起来的微分的共同核正是 $F_i$。所有这些函数一起给坐标：如果一个切向量同时被每块的两个微分消去，它属于所有 $F_i$ 的交，故为零。维数相同，逆函数定理便给所需局部坐标。此时 $E_i$ 正是第 $i$ 对坐标的切方向，$\lambda_i$ 只依赖这对。自伴性（23.1）给 $\omega_0(E_i,E_j)=0$ 当 $i\ne j$，因而 $\omega_0=\sum_i a_i\,du_i\wedge dv_i$，且各 $a_i$ 非零。由于 $d\omega_0=0$，一个含两条第 $i$ 块微分与一条其他块微分的分量，仅从 $da_i\wedge du_i\wedge dv_i$ 得到，故各 $a_i$ 也只依赖本块。

固定当地的积分下限 $v_i^0$，令 $q_i=u_i,p_i=\int_{v_i^0}^{v_i}a_i(u_i,s)\,ds$。因此 $dq_i\wedge dp_i=a_i\,du_i\wedge dv_i$，且 $\partial p_i/\partial v_i=a_i$ 非零。这使每一块成为 Darboux 对，又不改变它的特征子丛，由 $\rho_1=N\rho_0$ 立得（23.4）。若 $d\lambda_i\ne0$，则先在该二维块把 $u_i$ 改成 $\lambda_i$ 后再作上述积分，坐标的秩不受影响。这一构造并未断言能在多个特征值碰合时仍由谱标记相同的块。

## 23.3 从特征值读出一串函数

由 $d\lambda_i$ 消去 $E_j$（$j\ne i$）及 $N|_{E_i}=\lambda_i\,\mathrm{Id}$，得到对偶算子行为 $N^*d\lambda_i=\lambda_i d\lambda_i$。由（23.1），$\rho_1=N\rho_0=\rho_0 N^*$：对任意 $\alpha$，
$\iota_{N\rho_0\alpha}\omega_0=-N^*\alpha$，而 $\rho_0$ 按负收缩约定把 $N^*\alpha$ 送到同一个向量。于是定义
$$
H_k=\frac{\operatorname{tr}(N^{k+1})}{2(k+1)}
    =\frac1{k+1}\sum_{i=1}^d\lambda_i^{k+1}\qquad(k\ge0),
$$
便有
$$
\rho_1dH_k
=\rho_0\sum_i \lambda_i^k N^*d\lambda_i
=\rho_0dH_{k+1}.
$$
若所有 $d\lambda_i$ 非零，它们各自在不同的二维块上非零，故相互独立；$dH_0,\ldots,dH_{d-1}$ 与它们之间的矩阵是 Vandermonde 矩阵，行列式 $\prod_{i<j}(\lambda_j-\lambda_i)$ 非零。这才给出 $d$ 个局部独立且在两种括号下都对合的函数。若若干特征值为常数，坐标规范形仍可能成立，但这组函数未必独立。关于完整的兼容条件和更一般情形，可参考 [Kosmann-Schwarzbach 与 Magri 对 Poisson–Nijenhuis 结构的原始系统研究](https://www.numdam.org/item/AIHPA_1990__53_1_35_0/)；本章只使用上面明确的非退化、二维实谱分块条件。

## 习题

[查看本章题解](SOLUTIONS.md#第二十三章)

<div data-mb-exercise="ch23-ex01">

**练习 23.1。** 在平面上取 $\pi_0=\partial_x\wedge\partial_y$、$\pi_1=f\pi_0$，其中 $f$ 光滑。求 $N$，不借助命题 23.1 而直接算出 $T_N$。是否需要 $f$ 处处不为零？

</div>

<div data-mb-exercise="ch23-ex02">

**练习 23.2。** 回到例 22.2，求比较算子 $N$ 在两个坐标块上如何作用，并在 $X=\partial_x,Y=\partial_z$ 上算 $T_N(X,Y)$。

</div>

<div data-mb-exercise="ch23-ex03">

**练习 23.3。** 假设 $\omega_0=\sum_{i=1}^2(1+v_i^2)\,du_i\wedge dv_i$，$N$ 在第 $i$ 对 $(u_i,v_i)$ 上乘 $\lambda_i$，其中 $\lambda_1=u_1,\lambda_2=2+u_2$，且 $|u_i|<1/2$。以 $q_i=\lambda_i$ 找到两个 $p_i$，并写出两个 Poisson 双向量。

</div>

<div data-mb-exercise="ch23-ex04">

**练习 23.4。** 在有三个正则二维特征块的情形，显式写出 $(dH_0,dH_1,dH_2)$ 关于 $(d\lambda_1,d\lambda_2,d\lambda_3)$ 的系数行列式。若 $d\lambda_2$ 在一点为零，三个 $dH_k$ 在该点最多有几维？

</div>

<div data-mb-exercise="ch23-ex05">

**练习 23.5。** 在 $\mathbb R^4$ 的标准辛坐标中，取 $N$ 在两个坐标块分别乘 $1,2$。由此得到的 $\pi_1$ 是否与 $\pi_0$ 相容？特征值构造的 $H_k$ 是否独立？再给出两个与这条谱链无关、却在两种括号下都对合且独立的函数。

</div>
