# 第四十章　将二维 Euler 方程只保留有限个 Fourier 模态，哪些守恒结构仍然完整

第三十八章利用二维理想流的动能与涡量平方能的共同守恒，讨论最低谱壳的集合稳定性。若想从守恒规律进一步构造统计平衡分布，首先需要一个有限维、可讨论普通 Lebesgue 体积的数学系统。本章取有限对称 Fourier 集合，对 Euler 涡量方程作正交 Galerkin 截断：不仅证明原来的两个二次守恒量仍被精确保留，而且证明截断向量场在系数相空间中的散度为零。这两个事实将在下一章一起用于构造 Gaussian 不变概率律。有限截断一般不保留无限维输运方程的所有其他不变量，因此要准确判断哪些结论仍成立。

## 40.1　正交谱截断成为有限维多项式 ODE

取二维单位角周期环面 $\mathbb T^2=(\mathbb R/2\pi\mathbb Z)^2$，使用归一化面积测度 $\langle\cdot\rangle$，如第三十八章。设有限非空集合 $\mathcal K\subset\mathbb Z^2\setminus\{0\}$ 在负号下对称，即 $k\in\mathcal K$ 当且仅当 $-k\in\mathcal K$。令 $V_{\mathcal K}$ 为由这些波数张成的实值三角多项式空间（均值零）。$P_{\mathcal K}$ 是 $L^2$ 到此空间的正交投影。未知涡量 $\omega(t)\in V_{\mathcal K}$，取流函数 $-\Delta\psi=\omega$ 且 $\langle\psi\rangle=0$，速度为 $\mathbf u=(\psi_y,-\psi_x)$。带截断的涡量方程定义为
$$
 \frac{d\omega}{dt}=-P_{\mathcal K}(\mathbf u\cdot\nabla\omega).
 \tag{40.1}
$$
它不同于先精确求解无限维方程、再取有限低频系数：未保留模态对演化的反馈也被截掉。这里采用正交投影是为了保留若干代数结构。

写 $\omega_k$ 为复 Fourier 系数，$\omega_{-k}=\overline{\omega_k}$。对 $p=(p_1,p_2)$ 记 $p^\perp=(p_2,-p_1)$。则有 $\psi_p=\omega_p/|p|^2$、$\mathbf u_p=i p^\perp\omega_p/|p|^2$。所以 (40.1) 的有限系数方程为
$$
 \dot\omega_k=\sum_{\substack{p,q\in\mathcal K\\p+q=k}}
               \frac{p^\perp\cdot q}{|p|^2}\omega_p\omega_q,
       \qquad k\in\mathcal K .
 \tag{40.2}
$$
该式保持实值共轭条件：将 $k,p,q$ 同时取负，系数 $p^\perp\cdot q/|p|^2$ 不变。因此任选一半波数 $\mathcal K_+\subset\mathcal K$，每对 $\{k,-k\}$ 恰取一个，共 $m$ 个波数；写 $\omega_k=z_k=x_k+iy_k$ 在这半集合上，其他系数由共轭给出。方程成为 $\mathbb R^{2m}$ 上的实二次多项式 ODE。初值问题有唯一局部解；下一节的守恒给全局延拓。

## 40.2　两个二次守恒律的延续

和第三十八章一致，定义
$$
 E=\tfrac12\langle|\nabla\psi|^2\rangle
       =\tfrac12\sum_{k\in\mathcal K}\frac{|\omega_k|^2}{|k|^2},
 \qquad
 Z=\tfrac12\langle\omega^2\rangle
       =\tfrac12\sum_{k\in\mathcal K}|\omega_k|^2 .
 \tag{40.3}
$$

**定理 40.1（截断系统的精确守恒和全局性）。** (40.1) 的任意有限维实初值具有全时间唯一光滑解，并且 $E$、$Z$ 两者沿解严格守恒。

**证明。** 对 $Z$ 求导，因 $\omega=P_{\mathcal K}\omega$ 且投影自伴，
$$
 \dot Z=-\langle\omega P_{\mathcal K}(\mathbf u\cdot\nabla\omega)\rangle
       =-\tfrac12\langle\mathbf u\cdot\nabla(\omega^2)\rangle=0.
$$
最后用周期分部积分及 $\operatorname{div}\mathbf u=0$。对 $E=\frac12\langle\omega,(-\Delta)^{-1}\omega\rangle$ 求导，使用反 Laplace 的自伴性，得到
$\dot E=\langle\psi\dot\omega\rangle=-\langle\psi\,\mathbf u\cdot\nabla\omega\rangle$。
再次分部积分，变成 $\langle\omega\,\mathbf u\cdot\nabla\psi\rangle=0$，因为 $\mathbf u\perp\nabla\psi$ 逐点成立；此处 $\psi$ 也属于截断空间，故投影已消去。两项守恒如证。$Z$ 为正定的有限维平方范数，所以解始终留在有界球中，有限维局部解的延拓定理给正、负时间均无有限时刻爆破。证毕。

连续 Euler 涡量方程对任意光滑函数 $\Phi$ 还形式守恒 $\int\Phi(\omega)$。对于 (40.1)，求导会出现 $P_{\mathcal K}\Phi'(\omega)$，除非该函数恰在截断空间（或能另外证明抵消），不能直接消去投影。所以本节只证明两个指定二次守恒量，不把任意截断系统都当作完整的无散输运。

## 40.3　截断向量场在相空间没有体积压缩

**定理 40.2（有限 Fourier 截断的 Liouville 恒等式）。** 在 $\mathbb R^{2m}$ 坐标 $(x_k,y_k)_{k\in\mathcal K_+}$ 中，(40.2) 的向量场 $F$ 有
$$
 \operatorname{div}_{\rm phase}F=0.
 \tag{40.4}
$$
故其全局流映射保持相空间 Lebesgue 测度。

**证明。** 对固定 $k\in\mathcal K_+$，(40.2) 的右端可能依赖 $\omega_k=z_k$ 或 $\omega_{-k}=\bar z_k$，这一点必须分别检查。若求和中 $p=k$ 或 $q=k$，另一个波数必须为零，而零不属于 $\mathcal K$，故这种项不存在。若 $p=-k$ 或 $q=-k$，另一个波数为 $2k$；若 $2k$ 不在集合中则不存在，若在集合中，这两个波数平行，$p^\perp\cdot q=0$，对应项也为零。故 $\dot z_k$ 不含 $z_k$ 或 $\bar z_k$，其两个实分量都不依赖 $x_k,y_k$。于是 $\partial_{x_k}\dot x_k+\partial_{y_k}\dot y_k=0$ 对每个所选波数成立，求和即 (40.4)。

由全局 ODE 唯一性，流 $T_t$ 是可微双射且逆为 $T_{-t}$。变分方程的 Jacobi 行列式公式给
$\frac d{dt}\det DT_t(z)=(\operatorname{div}_{\rm phase}F)(T_t z)\det DT_t(z)$，初值为一。由 (40.4)，该行列式恒为一。对 Lebesgue 积分作变量替换，得到测度保持。证毕。

这是有限维坐标空间的散度，而不是物理空间内 $\operatorname{div}\mathbf u=0$ 的同一个等式。后者用于能量守恒，前者用于系数相空间的体积保持。在截断系统中需要分别证明。

## 40.4　守恒量的函数为什么给不变概率密度

**命题 40.3（基于守恒量的不变密度）。** 设 $h:\mathbb R^2\to[0,\infty)$ Borel 可测，并且
$0<Z_h=\int_{\mathbb R^{2m}} h(E(z),Z(z))dz<\infty$。
则相空间概率测度
$$
 d\mu_h(z)=Z_h^{-1}h(E(z),Z(z))\,dz
 \tag{40.5}
$$
在 (40.2) 的每个流映射下不变。

**证明。** 对任意有界可测 $g$，应用变量替换 $w=T_tz$，由定理40.2 知 $dz=dw$。再由定理40.1，$E(T_{-t}w)=E(w), Z(T_{-t}w)=Z(w)$。所以 $\int g(T_tz)h(E(z),Z(z))dz=\int g(w)h(E(w),Z(w))dw$，归一化即得不变性。证毕。

**例题 40.4（有限球体上的均匀测度）。** 取 $h(E,Z)={\bf1}_{Z\le R^2}$，$R>0$。因 $\mathcal K$ 对称，在半集合实坐标下 $Z=\sum_{k\in\mathcal K_+}|z_k|^2$，所以这是 $\mathbb R^{2m}$ 半径 $R$ 球体上的归一均匀测度。它在截断 Euler 流下不变。这个不变性只说从该分布抽取初值之后，每个固定时刻的边际分布相同；并不证明单个轨迹就会均匀探索整个球体，也不证明遍历性。

下一章将选取指数函数 $h(E,Z)=e^{-\alpha E-\beta Z}$，在它可归一的参数区域中求每个模式的精确 Gaussian 方差，并研究接近归一化边界时低谱壳怎样出现大占据。

## 习题

<div data-mb-exercise="ch40-ex01">

**练习 40.1。** 从 Fourier 展开直接推导 (40.2) 的系数符号，验证同时替换 $(k,p,q)$ 为其负号时实值共轭条件被保持。

</div>

<div data-mb-exercise="ch40-ex02">

**练习 40.2。** 若截断集合中的全部波数满足 $|k|^2=\Lambda$（同一 Laplace 谱壳），证明所有截断解都是稳态。

</div>

<div data-mb-exercise="ch40-ex03">

**练习 40.3。** 对一个非零波数 $k$，列出方程 (40.2) 的右端可能含有 $\omega_k$ 或 $\omega_{-k}$ 的组合，并证明其贡献均为零。为什么这比仅检查复数变量的形式偏导更完整？

</div>

<div data-mb-exercise="ch40-ex04">

**练习 40.4。** 对有限维相空间中的球体均匀律 $Z\le R^2$，用极坐标求 $\mathbb E Z$，其中半集合波数数目为 $m$。

</div>

<div data-mb-exercise="ch40-ex05">

**练习 40.5。** 设 $\mathcal K\subset\mathbb Z^2\setminus\{0\}$ 有限对称，且不存在 $p,q,k\in\mathcal K$ 满足 $p+q=k$。说明截断流为什么退化，给出一个具体这样的非空集合，并解释这为何反驳对所有截断集合都声称不变测度遍历的结论。

</div>
