# 第五十一章　射影空间的典范丛与 Fubini–Study 形式

射影空间的仿射坐标可以把一个局部开集写成 $\mathbb C^n$，却不能把各图的坐标体积形式不加修改地拼成全局全纯体积。换分母时，恰好有 $n+1$ 个齐次比例因子一起出现。与此同时，各图上的平方范数又能取对数来保留一份全局正的几何量。这两个计算都来自同一个齐次代表，但一个记录全纯顶形式的换标尺，另一个记录曲率。

## 51.1　换齐次代表时，顶形式怎样缩放

对复维数 $n$ 的复流形 $X$，**典范丛** $K_X$ 是全纯余切丛的最高外幂 $\bigwedge^n T^{*(1,0)}X$，局部标架可取坐标微分的楔积。在 $\mathbb P^n$ 上，用标准图的齐次代表
$$
           \sigma_i([Z])=Z/Z_i\in\mathbb C^{n+1}\setminus\{0\}.
$$
在非零向量空间上定义全纯 $n$ 形式 $\Theta$，其在 $W\ne0$ 与向量 $V_1,\ldots,V_n$ 上的值为
$$
           \Theta_W(V_1,\ldots,V_n)=\det[W,V_1,\ldots,V_n].
$$
沿 $\sigma_i$ 拉回时，第 $i$ 个坐标恒为一且其微分为零，按第一列展开行列式得到局部标架
$$
 \omega_i=\sigma_i^*\Theta=(-1)^i
                   \bigwedge_{\substack{0\le j\le n\\j\ne i}}
                                \mathrm d(Z_j/Z_i),
\tag{51.1}
$$
楔积按指标递增。

在重叠处 $\sigma_j=a\sigma_i$，其中 $a=Z_i/Z_j$ 全纯且非零。对底域切向量 $\xi$，$d(a\sigma_i)(\xi)=a\,d\sigma_i(\xi)+(da(\xi))\sigma_i$。代回行列式时，含 $(da(\xi))\sigma_i$ 的项因与第一列平行而为零，剩余 $n+1$ 列各提出 $a$，于是
$$
           \omega_j=(Z_i/Z_j)^{n+1}\omega_i .
\tag{51.2}
$$
这正是[第五十章](50_projective_space_and_homogeneous_line_bundles.md)中 $\mathcal O(-1)^{\otimes(n+1)}$ 的标架过渡关系，因此以对应的局部标架粘合给出
$$
                       K_{\mathbb P^n}\simeq\mathcal O(-n-1).
\tag{51.3}
$$

## 51.2　对数势的差不会改变复二阶导数

在 $U_i$ 上令
$$
 \phi_i=\log\|\sigma_i\|_2^2
       =\log\!\left(1+\sum_{j\ne i}|Z_j/Z_i|^2\right).
$$
换图给 $\phi_j=\phi_i+\log|Z_i/Z_j|^2$。后面一项局部是一个全纯对数的两倍实部，所以 $\partial\bar\partial$ 为零。故各图的
$$
                \omega_{\mathrm{FS}}=\frac{i}{2\pi}\partial\bar\partial\phi_i
\tag{51.4}
$$
粘成全局光滑实 $(1,1)$ 形式，称为 **Fubini–Study 形式**，式 (51.4) 分子上的 $i$ 是虚数单位，这里固定了 $1/(2\pi)$ 的归一化。它为实形式是因为复共轭交换 $\partial,\bar\partial$ 并将 $i$ 变号，而 $\bar\partial\partial=-\partial\bar\partial$；又 $d\omega_{\mathrm{FS}}=0$ 由微分的这些关系直接得到。

在一张图记仿射坐标为 $z=(z_1,\ldots,z_n)$，$S=1+\|z\|_2^2$。由坐标求导，
$$
 (\phi_i)_{z_j\bar z_k}
       =\frac{\delta_{jk}}{S}-\frac{\bar z_j z_k}{S^2},
 \qquad
 \mathcal L_{\phi_i}(z;\xi)
       =\frac{S\|\xi\|_2^2-|\sum_j\bar z_j\xi_j|^2}{S^2}
       \ge \frac{\|\xi\|_2^2}{S^2}.
\tag{51.5}
$$
最后一步是 Cauchy–Schwarz。所以全局形式闭且正定，是一个 Kähler 形式（即给出 Hermitian 正度量的实闭 $(1,1)$ 形式）。当 $z\ne0$，特征方向可取平行于 $z$ 的方向与其 Hermitian 正交补，特征值分别为 $S^{-2}$ 与 $S^{-1}$；原点所有特征值均为一。故其 Levi 行列式是 $S^{-n-1}$。

## 51.3　归一化及其线丛读法

因为 $i\,\mathrm dz_j\wedge \mathrm d\bar z_j=2\,\mathrm dx_j\wedge\mathrm dy_j$，将 (51.4) 取 $n$ 次楔积，在仿射图上得到
$$
     \omega_{\mathrm{FS}}^n=\frac{n!}{\pi^n}
                    (1+\|z\|_2^2)^{-n-1}\,\mathrm dV(z).
\tag{51.6}
$$
这里楔积系数是 Levi 行列式，可在一点以正交特征基对角化后将 $n$ 个因子相乘验证。仿射图的补集是一个射影超平面，在其他图上由一个复坐标为零给出，故在实 $2n$ 维光滑体积下为零。因此可以在一张 $\mathbb C^n$ 图上积分。单位实球面的面积 $2\pi^n/(n-1)!$ 可由 Gaussian 积分与径向坐标比较得到。用 $t=r^2/(1+r^2)$，于是
$$
 \int_{\mathbb P^n}\omega_{\mathrm{FS}}^n
   =2n\int_0^\infty\frac{r^{2n-1}}{(1+r^2)^{n+1}}\,\mathrm dr
   =n\int_0^1t^{n-1}\,\mathrm dt=1 .
\tag{51.7}
$$

重言线丛 $\mathcal O(-1)$ 的标架 $e_i=\sigma_i$ 继承环境 Hermitian 范数，其范数平方为 $e^{\phi_i}$；对偶标架的范数平方则为 $e^{-\phi_i}$。一般全纯线丛的局部标架范数平方为 $h_i$ 时，形式 $-\frac{i}{2\pi}\partial\bar\partial\log h_i$ 称为该度量的**第一 Chern 形式**。换标架只乘一个非零全纯函数的模平方，所以该形式仍全局良定义。由此 $\mathcal O(1)$ 的这个度量的 Chern 形式正是 $\omega_{\mathrm{FS}}$，$\mathcal O(k)$ 的相应张量或对偶度量给 $k\omega_{\mathrm{FS}}$。于是 (51.3) 还可在一条射影直线上读成典范丛的曲率积分 $-(n+1)$，不是一个依赖仿射分母选择的数。

## 习题

<div data-mb-exercise="ch51-ex01">

**练习 51.1。** 在 $\mathbb P^1$ 的两个标准坐标 $z=Z_1/Z_0$、$w=Z_0/Z_1$ 中计算 $dw$ 与 $dz$ 的关系，说明用 (51.1) 的两张标架时，比例与 $\mathcal O(-2)$ 完全一致。

</div>

<div data-mb-exercise="ch51-ex02">

**练习 51.2。** 将 $\mathbb P^m$（$1\le m<n$）以最后 $n-m$ 个齐次坐标为零嵌入 $\mathbb P^n$。证明拉回的 Fubini–Study 形式就是较低维空间自己的 Fubini–Study 形式，并算其 $m$ 次楔积的积分。

</div>

<div data-mb-exercise="ch51-ex03">

**练习 51.3。** 对标准仿射图内的欧氏开球 $\{\|z\|_2<R\}$，$R>0$，计算 $\int_{\|z\|_2<R}\omega_{\mathrm{FS}}^n$。令 $R\to\infty$ 会得到什么？

</div>

<div data-mb-exercise="ch51-ex04">

**练习 51.4。** 若将全纯线丛的 Hermitian 度量乘上全局正光滑函数 $b$，写出第一 Chern 形式的变化。证明在同一紧致闭复曲线上，改度量不改变该形式的积分。

</div>

<div data-mb-exercise="ch51-ex05">

**练习 51.5。** 用 (51.3) 和第五十章的齐次多项式刻画，证明 $n\ge1$ 时不存在非零的全局全纯 $n$ 形式。再求典范丛在一条射影直线上的第一 Chern 形式积分。

</div>

[本章习题解答](SOLUTIONS.md#第五十一章)
