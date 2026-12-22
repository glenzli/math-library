# 第九章　用对偶法得到温度的平方积分误差率

上一章的边界修正只能在能量范数里直接给出平方根误差：边界附近的梯度本身并不小，只是这片区域薄。若只比较两份温度数据，并不需要逐点核对它们的梯度；可以给误差配一个新的热源，让它先通过椭圆方程。新的方程也有薄边界条带，恰好给出第二个平方根因子。本章把这个乘积写成完整的估计，再用一根周期分层的杆算出，温度的一阶误差确实有可能达到上界的阶。

## 9.1 把平方积分误差写成一次椭圆配对

沿用第八章的 $\Omega,A,A_{\rm hom}$ 和零 Dirichlet 条件，且使用常系数方程的正则性输入：对于任意 $g\in L^2(\Omega)$，均匀化弱解 $v_0$ 有
$$
\|v_0\|_{H^2(\Omega)}\le C_{\rm reg}\|g\|_2.
\tag{9.1}
$$
这是有界 $C^2$ 区域上的经典常系数 Dirichlet 正则性结论，本章引用而不证明；重要的是常数与 $g$ 无关。并不需要同样的 $H^2$ 界对振荡系数一致成立。记解算子 $T_\varepsilon f=u_\varepsilon$、$T_0f=u_0$；视为 $L^2(\Omega)$ 到自身的算子。

**定理 9.1（温度的 $L^2$ 误差率）。** 存在与 $\varepsilon$ 和 $f$ 无关的常数 $C$，对充分小的 $\varepsilon>0$ 有
$$
\|u_\varepsilon-u_0\|_2\le C\varepsilon\|f\|_2 .
\tag{9.2}
$$
等价地，$\|T_\varepsilon-T_0\|_{L^2\to L^2}\le C\varepsilon$。

**证明。** 取任意 $g\in L^2(\Omega)$，写 $v_\varepsilon=T_\varepsilon g$ 和 $v_0=T_0g$。暂以 $u_0$、$v_0$ 的 $H^2$ 范数记账。将原问题和对偶问题分别写成正确子加误差：
$$
E_u=u_\varepsilon-W_\varepsilon(u_0),\qquad
E_v=v_\varepsilon-W_\varepsilon(v_0).
$$
由于 $A$ 对称，微观双线性型也对称，所以可以测试对偶方程后交换参数。再用第八章的残差得到
$$
\int_\Omega E_u g=a_\varepsilon(E_u,v_\varepsilon)
=-R_\varepsilon(u_0;W_\varepsilon(v_0))-R_\varepsilon(u_0;E_v).
\tag{9.3}
$$
先看第一项。按 (8.5)，内部通量误差带着 $\varepsilon$，配 $\nabla W_\varepsilon(v_0)$ 的全局范数，得 $C\varepsilon\|u_0\|_{H^2}\|v_0\|_{H^2}$。边界误差的范数虽只有 $\sqrt\varepsilon$，却仅在 $\Omega_{2\varepsilon}$ 有贡献；由 (8.6)，测试梯度在同一条带上的范数也至多 $C\sqrt\varepsilon\|v_0\|_{H^2}$。两项乘起来仍是 $\varepsilon$ 阶。再看第二项：(8.5) 给 $R_\varepsilon$ 对梯度范数的整体界 $C\sqrt\varepsilon\|u_0\|_{H^2}$，定理 8.5 给 $\|\nabla E_v\|_2\le C\sqrt\varepsilon\|v_0\|_{H^2}$，乘积同阶。因此
$$
\left|\int_\Omega E_u g\right|\le
C\varepsilon\|u_0\|_{H^2}\|v_0\|_{H^2}.
$$
用 (9.1) 同时对 $f,g$ 估计，再对 $\|g\|_2=1$ 取上确界，得到 $\|E_u\|_2\le C\varepsilon\|f\|_2$。由 (8.6)，$\|W_\varepsilon(u_0)-u_0\|_2\le C\varepsilon\|u_0\|_{H^2}$，最后用三角不等式得 (9.2)。

这里是把条带内的误差与条带内的测试配对，不是把全域估计的平方根简单平方。对非对称系数，(9.3) 需改用转置系数的对偶方程和相应的正确子，不能直接使用同一算子；本章也不推广到粗糙域。更一般的周期零 Dirichlet 算子估计可对读 [Suslina 的原文](https://arxiv.org/abs/1201.2286) 和 [Shen 的讲义](https://arxiv.org/abs/1710.11257)。

## 9.2 一根杆：非零的一阶误差

**例 9.2。** 在 $(0,1)$ 上取倒数导率 $b(y)=a(y)^{-1}=1+\alpha\sin(2\pi y)$，$0<|\alpha|<1$，令 $f=1$、$\varepsilon=1/n$ 且 $k=2\pi n$。把 $-(a^\varepsilon u_\varepsilon')'=1$ 积分一次，得
$$
u_\varepsilon'=(c_\varepsilon-x)(1+\alpha\sin(kx)),\qquad
c_\varepsilon=\frac{\int_0^1 x(1+\alpha\sin(kx))\,\mathrm dx}{\int_0^1(1+\alpha\sin(kx))\,\mathrm dx}
=\frac12-\frac{\alpha}{k}.
$$
这里分母为 $1$，而 $\int_0^1 x\sin(kx)\,\mathrm dx=-1/k$。第一章的调和平均给 $A_{\rm hom}=1$，故 $u_0=x(1-x)/2$。将梯度差从零积分到 $x$，精确得到
$$
u_\varepsilon(x)-u_0(x)
=\frac{\alpha}{k}(c_\varepsilon-x)(1-\cos(kx))-\frac{\alpha}{k^2}\sin(kx).
\tag{9.4}
$$
等式在两个端点都为零，且求导回到原来的通量公式。乘 $k$ 后，分式中的 $c_\varepsilon$ 换为 $1/2$ 只造成 $O(k^{-1})$ 的一致误差。因为
$(1-\cos(kx))^2=\tfrac32-2\cos(kx)+\tfrac12\cos(2kx)$，用分部积分可知后两项与固定多项式 $(1/2-x)^2$ 的积分趋零。因此
$$
\lim_{n\to\infty} k\|u_\varepsilon-u_0\|_2
=|\alpha|\sqrt{\frac32\int_0^1(1/2-x)^2\,\mathrm dx}
=\frac{|\alpha|}{\sqrt8},
\qquad
\lim_{n\to\infty}\frac{\|u_\varepsilon-u_0\|_2}{\varepsilon}
=\frac{|\alpha|}{4\sqrt2\,\pi}.
$$
在这个固定光滑介质、固定热源的例子里，不能把 (9.2) 改成 $o(\varepsilon)$。

这个例子还分清两个边界问题。胞势为 $\chi(y)=-\alpha\cos(2\pi y)/(2\pi)$，于是 $(1+(\chi')^\varepsilon)u_0'$ 与 $u_\varepsilon'$ 的差只有 $(1/2-c_\varepsilon)(1+\alpha\sin(kx))$；这说明本例中的**校正后**梯度误差可以小到 $\varepsilon$。但 $\Psi_\varepsilon(u_0)$ 的正确子项在端点非零。要在此例中构造零边界近似，可以从它减去连接两个端值的仿射函数，增加的梯度也仅为 $O(\varepsilon)$。这是特定一维情形的端点修正，并不把第八章的一般 $\sqrt\varepsilon$ 上界提升为 $\varepsilon$。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 在 $(0,1)$ 上令 $f=1$，$b=a^{-1}$ 为任意正的光滑周期函数。设 $\bar b=\int_0^1 b$，$\varepsilon>0$ 不要求使 $1/\varepsilon$ 为整数。利用 $b-\bar b$ 的周期原函数，证明通量常数满足 $c_\varepsilon=1/2+O(\varepsilon)$，并证 $\|u_\varepsilon-\bar b\,x(1-x)/2\|_\infty=O(\varepsilon)$。给出常数可以依赖哪些量。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 对例 9.2 求出温度差的空间平均 $\int_0^1(u_\varepsilon-u_0)\,\mathrm dx$ 的精确值。为什么这个量可以比 $L^2$ 误差小一个阶？给出一个平方积分范数为一、允许随 $\varepsilon$ 变化的观测，使配对读数正好等于 $L^2$ 误差。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 对称系数下，用弱式证明 $\int g T_\varepsilon f=\int f T_\varepsilon g$ 和 $\int f T_\varepsilon f\ge0$。设 $S=T_\varepsilon-T_0$，若对所有实值 $h$ 已知 $|\int hSh|\le D\varepsilon\|h\|_2^2$，不用谱定理证明 $\|S\|_{L^2\to L^2}\le D\varepsilon$，不要引入系数 $2$ 的损失。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 设一个新的近似 $\widetilde W_\varepsilon(u_0)\in H^1_0$ 的残差由两项组成：一项与 $\nabla v$ 的全域配对的系数向量范数至多 $C\varepsilon^p\|u_0\|_{H^2}$，另一项只支撑在 $\Omega_{2\varepsilon}$、系数向量范数至多 $C\varepsilon^q\|u_0\|_{H^2}$，其中 $p,q>0$。对偶问题仍用本章的 $W_\varepsilon(v_0)$。证明 $u_\varepsilon-\widetilde W_\varepsilon(u_0)$ 的 $L^2$ 界的指数是 $\min(p,q+\tfrac12)$。若还已知 $\|\widetilde W_\varepsilon(u_0)-u_0\|_2\le C\varepsilon^r\|u_0\|_{H^2}$，应怎样修改最终指数？

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 将例 9.2 的倒数导率改为 $1+\alpha\cos(2\pi y)$，其余条件不变。求 $c_\varepsilon$，计算 $\lim_{n\to\infty}\|u_\varepsilon'-u_0'\|_2^2$，并求显式的胞势、验证不加截断的 $\Psi_\varepsilon(u_0)$ 此时恰好满足两端零值，且梯度误差是 $O(\varepsilon)$。

</div>
