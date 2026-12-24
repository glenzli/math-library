# 第二十一章　空心杆多了一圈内壁，为什么不能把应力势也设成零

把圆杆的中间挖空，剩下的材料仍围成一圈。看起来可以照旧解同一个 Poisson 方程，并在所有边界涂上同一个零值；这样确实不会在侧壁产生法向牵引。但是拿着这个剪应力场沿孔走一圈，再按它恢复翘曲，终点未必回到原来的高度。内壁上的常数正是用来补偿这个落差的，它不是多余的解，也不是随意加的边界荷载。

## 21.1 内壁的常数由穿过边界的通量决定

截面为 $\Omega=D\setminus\bigcup_{j=1}^m\overline{H_j}$，$D$ 与各孔 $H_j$ 都有光滑 Jordan 边界，各闭孔互不相交且离外边界有正距离。记外边界为 $\Gamma_0$、内边界为 $\Gamma_j=\partial H_j$，法向 $n$ 一律指向材料外部。仍用[上一章](20_saint_venant_torsion_and_prandtl_potential.md)的 $b=(-y,x)$、$q=b+\nabla w$。令 $R(x,y)=(-y,x)$ 表示逆时针转九十度，则与材料正向相符的切向为 $\tau=Rn$，在内壁沿顺时针。找势的方式改为
$$
 -\Delta\phi=2,\qquad
 \phi|_{\Gamma_0}=0,\qquad \phi|_{\Gamma_j}=c_j,\qquad q=-R\nabla\phi .
 \tag{21.1}
$$
此时 $q-b$ 无旋，所以局部能恢复 $w$。要得到全局单值的 $w$，只需并且必须让每个独立绕孔周期为零。因为 $q\cdot\tau=-\partial_n\phi$，又因内壁法向指入孔，
$$
 \int_{\Gamma_j} b\cdot\tau\,\mathrm ds
 =\int_{\Gamma_j}(x,y)\cdot n\,\mathrm ds=-2|H_j|,
$$
故周期条件化为
$$
 \int_{\Gamma_j}\partial_n\phi\,\mathrm ds=2|H_j|
       \quad(1\le j\le m).
 \tag{21.2}
$$
只需检测这 $m$ 个周期，因为任何闭环在平面有孔区里的同调类是各孔绕圈的整数和，而无旋场沿同调闭路的积分相同。这与[有孔截面上的 Airy 势](14_global_airy_potential_force_and_moment_periods.md)一样要检查闭路，但此处检查的是恢复翘曲的一个标量，而不是 Airy 势的线性增量。

## 21.2 一个正定的有限线性系统补全边界值

设 $\phi_0$ 是外壁和所有内壁均取零的 Poisson 解。设 $h_j$ 是调和函数，在 $\Gamma_j$ 上取一，在其他边界上取零。按唯一性，给定 $c_j$ 时
$$
 \phi=\phi_0+\sum_{j=1}^m c_j h_j,\qquad
 C_{ij}=\int_\Omega\nabla h_i\cdot\nabla h_j
       =\int_{\Gamma_i}\partial_n h_j\,\mathrm ds .
$$

**定理 21.1（孔的周期修正）。** 求解
$$
 Cc=d,\qquad d_i=2\left(|H_i|+\int_\Omega h_i\right).
 \tag{21.3}
$$
得到唯一满足 (21.1)–(21.2) 的势。计算扭转截面常数时，
$$
 J=2\left(\int_\Omega\phi+\sum_i c_i|H_i|\right)
   =J_0+d^{\mathsf T}C^{-1}d,\qquad
 J_0=\int_\Omega|\nabla\phi_0|^2 .
 \tag{21.4}
$$

**证明。** 若 $a^{\mathsf T}Ca=0$，则 $\sum a_jh_j$ 的梯度为零；它在连通材料上常值且外壁为零，逐一读内壁值得 $a_j=0$。所以 $C$ 正定。用 $\phi_0$ 测试 $h_i$ 的调和性得 $\int_\Omega\nabla h_i\cdot\nabla\phi_0=0$；把积分按 $\phi_0$ 的 Poisson 方程积分分部，同一积分又为 $2\int_\Omega h_i+\int_{\Gamma_i}\partial_n\phi_0\,\mathrm ds$。代回 (21.2) 得 (21.3)。

满足周期条件的 $q$ 能重建全局的 $w$，且和上一章一样，散度为零与侧面无牵引给出弱翘曲极小条件。因此物理截面常数仍为 $\int_\Omega |q|^2$。对 $\phi$ 用 (21.1)–(21.2) 积分分部，得 (21.4) 的第一个表达式；将梯度分成正交的 $\nabla\phi_0$ 与 $\sum c_j\nabla h_j$，得 $J=J_0+c^{\mathsf T}Cc=J_0+d^{\mathsf T}C^{-1}d$。$\square$

还可以让内壁常数作为试探函数的一部分来求解。令 $V$ 是外壁迹为零、每个内壁迹分别为常数的 $H^1(\Omega)$ 子空间，记 $v_i$ 为 $v$ 在内壁 $\Gamma_i$ 的值，则弱方程为
$$
 \int_\Omega\nabla\phi\cdot\nabla v
  =2\left(\int_\Omega v+\sum_i |H_i|v_i\right),\qquad v\in V .
 \tag{21.5}
$$
给每个孔填入对应的常值，$\phi$ 就变成整个外轮廓内的连续迹延拓，因此 (21.4) 左侧可以理解为这个填平势在整个 $D$ 上的二倍积分。并未把孔当成有剪应力的材料：常值填充区的梯度为零。

## 21.3 圆环上，径向对数项是怎样被排除的

取圆环 $a<r<R_0$。由径向对称，外壁取零的全部径向候选式是
$$
 \phi(r)=\frac{R_0^2-r^2}{2}+A\log(r/R_0).
$$
内壁法向为 $-\mathbf e_r$，其出法向通量为 $2\pi a^2-2\pi A$；(21.2) 要求它等于 $2\pi a^2$，故 $A=0$。所以 $q=b$，翘曲为常数，且
$$
 c_1=\frac{R_0^2-a^2}{2},\qquad
 J=\int_\Omega r^2=\frac{\pi}{2}(R_0^4-a^4).
 \tag{21.6}
$$
如果把两面都钉死为零，反而必须引入非零对数项。那是一个平衡且侧面无牵引的应力场，但无法通过单值翘曲位移实现。对薄圆环，这个错误不只是一个小系数，而会改变截面常数随厚度变化的阶数，见习题 21.4。

## 习题

<div data-mb-exercise="ch21-ex01">

**21.1　直接从弱方程找回孔壁通量。** 在 (21.5) 中分别选内部紧支试探与各个 $h_i$，证明先恢复 Poisson 方程、再恢复 (21.2)。解释为什么只选 $H_0^1(\Omega)$ 试探会漏掉后半步。

</div>

<div data-mb-exercise="ch21-ex02">

**21.2　算出误设零内壁后绕一圈的高度误差。** 在半径 $a,R_0$ 的圆环中把两壁都强制设为零；求 $A$，并求 $q-b$ 沿逆时针圆的周期。

</div>

<div data-mb-exercise="ch21-ex03">

**21.3　正确的内壁常数都是正的。** 由 $-\Delta\phi=2$、外壁零、孔壁均为常数以及 (21.2) 推出每个 $c_j>0$。可用最大值原理与边界点引理。

</div>

<div data-mb-exercise="ch21-ex04">

**21.4　错一个边值，薄环刚度差几个幂。** 固定 $R_0$，令 $a=R_0-\epsilon$。由圆环的调和测度求 $C_{11}$，再算 $J$ 和错误双零边值所得 $J_0$ 的首项，说明两者不同阶。

</div>

<div data-mb-exercise="ch21-ex05">

**21.5　加上周期修正不等于把孔填实。** (21.4) 表明 $J>J_0$。同时，设 $J_D$ 为填实所有孔后横截面的物理扭转常数，证明只要有非空开孔，就有 $J<J_D$。可从两截面上的翘曲极小化问题出发。

</div>
