# 第八章　法向二阶变分、Jacobi 算子与悬链面的指标

第二章沿固定的竖直方向拨动图像，面积的二阶项只含斜率与扰动的梯度。对一张不能用同一张图纸覆盖的极小曲面，更自然的做法是在每个点沿自己的法向推一小步。相邻点的法向并不平行，即使两个点推出去同样远，原来的格子也可能因此缩小。本章把这两种贡献分开：梯度会把膜拉长，原有曲率却会让面积降低。随后用平均曲率的线性化找出控制能量符号的函数，并据此算清完整悬链面有多少个独立的不稳定方向。

## 8.1 法向图的面积元

设 $X:M\to\mathbb R^3$ 是光滑、双侧浸入。双侧指能在整个参数曲面上选定一个光滑单位法向 $N$；即使像有重叠，法向仍是参数点上的量。以诱导度量记梯度、面积和 Laplace 算子为 $\nabla,dA,\Delta=\operatorname{div}\nabla$。形算子 $S$ 由 $dN=-dX\circ S$ 定义，第二基本形式为 $h(v,w)=\langle Sv,w\rangle$，平均曲率 $H=\frac12\operatorname{tr}S$。令 $f$ 在内部光滑且紧支撑，作法向变分
$$
X_\tau=X+\tau fN .
$$
非紧曲面的总面积可能无限，以下求的是 $X_\tau$ 和 $X$ 在支撑附近的面积差；在外部二者没有差别。若 $M$ 紧而有边界，也可只要求光滑的 $f$ 在边界为零。

**定理 8.1（法向面积公式）。** 一阶变分为 $-2\int_M Hf\,dA$。若 $X$ 极小，二阶变分为
$$
Q(f)=\int_M\bigl(|\nabla f|^2-|S|^2f^2\bigr)\,dA .
\tag{8.1}
$$

**证明。** 在任一点取两个单位主方向 $e_1,e_2$，对应曲率 $k_1,k_2$，写 $f_i=e_i f$。变分后的两根切向量为 $(1-\tau fk_i)dX(e_i)+\tau f_iN$。取叉积的平方长度，得到相对于原面积密度的平方
$$
\left(\frac{dA_\tau}{dA}\right)^2
=(1-\tau f k_1)^2(1-\tau f k_2)^2
+\tau^2\left[(1-\tau f k_2)^2 f_1^2+(1-\tau f k_1)^2 f_2^2\right].
$$
三个被平方的分量沿彼此正交的方向。小 $\tau$ 时两个 $1-\tau f k_i$ 都为正，开方到二阶：
$$
\frac{dA_\tau}{dA}
=1-\tau f(k_1+k_2)
 +\tau^2\left(f^2 k_1k_2+\tfrac12|\nabla f|^2\right)+O(\tau^3).
$$
余项在所涉及的紧区域一致，支撑外密度不变，故可在积分下求导。极小意味着 $k_2=-k_1$，于是 $2k_1k_2=-(k_1^2+k_2^2)=-|S|^2$，得到 (8.1)。

若另一条光滑变分有同样的初始速度 $fN$，它只可能在二阶加速度上有差别。面积密度对一阶空间导数的二阶链式法则表明，这一差项在积分中是原浸入沿加速度差的一阶变分。对一般初速度 $dX(T)+bN$，度量导数的迹给面积一阶密度 $\operatorname{div}T-2Hb$：切向项是 $\langle\nabla_{e_i}T,e_i\rangle$ 的和，法向项是 $-b\operatorname{tr}S$。若变分在边界固定或紧支撑，散度项的积分为零。所以在极小浸入处，加速度差不改变 (8.1)。这解释了为什么只用直线法向变分便可计算二阶型。

## 8.2 平均曲率的线性化

**定理 8.2（Jacobi 算子）。** 在上述欧氏法向变分下，即使原浸入不极小，仍有
$$
2\left.\frac{dH_\tau}{d\tau}\right|_{\tau=0}
=Lf,\qquad L=\Delta+|S|^2.
\tag{8.2}
$$
在极小浸入上，分部积分使 $Q(f)=-\int_M fLf\,dA$。一族极小浸入的变分速度取法向分量后，得到方程 $Lf=0$ 的解，称为 **Jacobi 函数**。

**证明。** 在局部坐标写 $g_{ij}=\langle X_i,X_j\rangle$、$h_{ij}=\langle X_{ij},N\rangle$。一点表示在 $\tau=0$ 求导。由 $N_i=-h_i{}^kX_k$，
$$
\dot g_{ij}=-2fh_{ij},\qquad
\dot g^{ij}=2fh^{ij},\qquad
\dot N=-dX(\nabla f).
$$
末式来自微分 $\langle N_\tau,N_\tau\rangle=1$ 和 $\langle N_\tau,(X_\tau)_i\rangle=0$。再微分 $h_{ij}$，用 $\langle N_{ij},N\rangle=-\langle N_i,N_j\rangle$ 及 $X_{ij}$ 的切向部分 $\Gamma_{ij}^k X_k$，得
$$
\dot h_{ij}=\partial_i\partial_j f-\Gamma_{ij}^{k}\partial_k f
                    -f h_i{}^k h_{kj}
           =(\nabla^2 f)_{ij}-f h_i{}^k h_{kj}.
$$
所以
$$
2\dot H=\dot g^{ij}h_{ij}+g^{ij}\dot h_{ij}
=2f|S|^2+\Delta f-f|S|^2 .
$$
这给 (8.2)。如果一族极小浸入起初的速度还含 $dX(T)$，就在局部先以 $-T$ 的流重新参数化，使初速度成为纯法向。重新参数化不改变恒为零的平均曲率，因此其初始法向分量满足 $Lf=0$。特别地，平移给出 $\langle N,e\rangle$（$e$ 是常向量），整体伸缩给出 $\langle X,N\rangle$。这些函数无需紧支撑，方程是局部的。

**推论 8.3（正解给出稳定性）。** 若开曲面片上 $w>0$ 且 $Lw=0$，则对每个紧支撑的 $f$，
$$
Q(f)=\int_M w^2|\nabla(f/w)|^2\,dA\ge0 .
\tag{8.3}
$$
更一般地，若 $Lw\le0$，右边还要加上非负项 $-\int_M (Lw/w)f^2\,dA$。

**证明。** 写 $f=wz$，把 $|\nabla(wz)|^2$ 中除 $w^2|\nabla z|^2$ 外的两项合成 $\langle\nabla w,\nabla(wz^2)\rangle$，分部积分即得。对极小图像，竖直平移的 Jacobi 函数 $\langle N,e_3\rangle$ 取向上法向时处处正；这给出它对一般紧支撑法向扰动的稳定性，而不仅限于第二章的图像变分。可与 [Meeks 和 Pérez 的极小曲面综述 §2.8](https://profmeeks.wordpress.com/wp-content/uploads/2013/11/per-bulletin.pdf#page=27) 所用的稳定算子比较。

## 8.3 完整悬链面恰有一个负方向

这里的**指标**是 $Q$ 在光滑紧支撑实函数空间上为负定的子空间的最大维数（若无上限，则为无穷）。负定要求子空间内每个非零函数都给负值；不是计算各种负扰动的数量。

**定理 8.4（悬链面指标为一）。** 对任意腰半径 $a>0$，完整悬链面
$$
X(u,v)=a(\cosh u\cos v,\cosh u\sin v,u),\qquad
u\in\mathbb R,\quad v\in\mathbb R/(2\pi\mathbb Z)
$$
的指标等于 $1$。

**证明。** 参数导数给公用长度系数 $a\cosh u$，由 $X_u\times X_v$ 选的法向是 $(-\operatorname{sech}u\cos v,-\operatorname{sech}u\sin v,\tanh u)$。与二阶参数导数取内积，$h_{uu}=-a,h_{vv}=a,h_{uv}=0$，所以 $|S|^2=2/(a^2\cosh^4u)$。代入 (8.1) 得
$$
Q(f)=\int_{\mathbb R}\int_0^{2\pi}
  \bigl(f_u^2+f_v^2-2\operatorname{sech}^2u\, f^2\bigr)\,dv\,du.
\tag{8.4}
$$
尺度 $a$ 消去了，故以下计算适用于所有腰半径。

分解 $f=\bar f+r$，其中 $\bar f(u)=(2\pi)^{-1}\int_0^{2\pi} f(u,v)\,dv$，而 $r$ 在每个圆的均值为零。交叉项对 $v$ 积分为零，故 $Q(f)=Q(\bar f)+Q(r)$。圆周上的 Fourier 展开给 $\int_0^{2\pi}r_v^2\,dv\ge\int_0^{2\pi}r^2\,dv$，因为非零整数频率的平方至少为 $1$。又 $w_1(u)=\operatorname{sech}u$ 满足
$$
w_1''+(2\operatorname{sech}^2u-1)w_1=0.
$$
把 (8.3) 的一维恒等式用于每条固定 $v$ 的 $r(\cdot,v)$，以 $2\operatorname{sech}^2u-1$ 作势，得到 $Q(r)\ge0$。

对均值部分，假定 $\bar f(0)=0$。在正半轴上用正解 $w_0=\tanh u$，在负半轴用 $w_0=-\tanh u$；两者均解 $w_0''+2\operatorname{sech}^2u\,w_0=0$。先在距零点 $\epsilon$ 之外对 (8.3) 分部积分。界项是 $[(w_0'/w_0)\bar f^{\,2}]$，在远端由紧支撑消掉，在 $\pm\epsilon$ 处趋于零，因为 $w_0'/w_0$ 的量级是 $1/\epsilon$，$\bar f^{\,2}=O(\epsilon^2)$。因此在两个半轴上分别取极限，得 $Q(\bar f)\ge0$。于是 $Q$ 在 $\bar f(0)=0$ 这一余维一子空间上非负；任意二维子空间都有非零向量落在这个超平面内，所以指标至多一。

为给出一个负方向，取一族平滑截断 $\chi_R$，在 $[-R,R]$ 等于 $1$，在 $[-R-1,R+1]$ 之外为零，且导数有统一上界。让 $f_R(u,v)=\chi_R(u)w_1(u)$。对一维势 $2\operatorname{sech}^2u-1$ 再用正解恒等式，
$$
\frac{Q(f_R)}{2\pi}
=\int_{\mathbb R} w_1^2(\chi_R')^2\,du
 -\int_{\mathbb R} w_1^2\chi_R^2\,du
\longrightarrow -2 .
$$
第一项只在远端而趋零，第二项趋于 $\int_{\mathbb R}\operatorname{sech}^2u\,du=2$。所以充分长的截断确实有负二阶变分，指标等于一。这一结论针对整张悬链面的紧支撑扰动，不是第三章固定两个圆环时的存在性结论。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 在单位圆盘上的平面 $X(x,y)=(x,y,0)$ 取 $N=e_3$，令 $f=1-x^2-y^2$。由 (8.1) 算二阶变分；再直接算曲面 $X_\tau$ 的面积到二阶，并核对二者。这个扰动虽不在边缘附近恒为零，为什么仍是固定边界变分？

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 半径 $R$ 的圆球取向外单位法向。对常值法向速度 $f=c$，用 (8.2) 算 $2\dot H$，再用半径变为 $R+\tau c$ 的精确平均曲率核对符号。解释为什么不能把 (8.1) 的极小曲面二阶式直接用于此球面。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 对定理 8.4 的悬链面，分别从竖直平移和整体伸缩得到两个只依赖 $u$ 的 Jacobi 函数。用一维方程 $w''+2\operatorname{sech}^2u\,w=0$ 直接核对，并解释为何这两个函数不能用来证明整张悬链面稳定。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 对 $m\ge1$ 和光滑紧支撑的实函数 $\psi$，取 $f(u,v)=\psi(u)\cos(mv)$。证明 $Q(f)\ge\pi(m^2-1)\int_{\mathbb R}\psi^2\,du$，并判断 $m=1$ 时非零试探函数可否达到零能量。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 把悬链面截为 $-U<u<U$，用紧支撑试探函数定义二阶稳定性。令 $u_*\tanh u_*=1$，其中 $u_*>0$。用 Jacobi 函数 $w(u)=1-u\tanh u$ 证明 $U\le u_*$ 时稳定，$U>u_*$ 时不稳定。对后半问可把 $w$ 在 $[-u_*,u_*]$ 之外接成零，再考察它和光滑扰动的二次型交叉项。

</div>
