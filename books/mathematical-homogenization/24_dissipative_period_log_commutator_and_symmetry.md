# 第二十四章　把一个快周期压成单个生成元，顺序信息放在哪里

如果只在每个快周期结束时取样，观察到的是同一个矩阵反复作用。它与平均方程的首阶相同，但[第二十三章](23_noncommuting_dissipative_matrix_averaging_and_order.md)已经算出：顺序反过来，下一阶一般不同。对单周期矩阵取离单位阵最近的对数，可将这种顺序效应写成一个常系数项，并找出什么样的对称安排会完全消去这一项。

## 24.1　单周期对数及其首个修正

沿用有限维有界周期模型。$H(r)\in\mathbb C^{d\times d}$ 为周期一、几乎处处 Hermitian、$0\preceq H(r)\preceq MI$，$r$ 是无量纲快时间，$\varepsilon>0$ 是周期长度。记 $U_\varepsilon(t,s)$ 为 $x'(t)=-H(t/\varepsilon)x(t)$ 的传播矩阵，
$$
    M_\varepsilon=U_\varepsilon(\varepsilon,0),\qquad
    \bar H=\int_0^1H(r)\,dr .
$$
在快时间里，一个周期满足 $V'(r)=-\varepsilon H(r)V(r)$。按积分方程重复代入，
$$
 M_\varepsilon=I-\varepsilon\bar H
       +\varepsilon^2\int_{0<s<t<1}H(t)H(s)\,ds\,dt
       +O(\varepsilon^3).
 \tag{24.1}
$$
含 $k$ 个因子的有序积分的范数至多 $M^k/k!$，故余项是算子范数的界，并适用于可测 $H$。特别地 $\|M_\varepsilon-I\|<1$ 当 $\varepsilon$ 充分小，可由绝对收敛幂级数定义对数
$$
     B_\varepsilon=\varepsilon^{-1}\log M_\varepsilon,\qquad
     \log(I+D)=\sum_{k\ge1}\frac{(-1)^{k+1}}{k}D^k .
$$
指数复合该对数给回 $I+D$：在 $\|D\|$ 充分小时按标量幂级数恒等式合并，所有项是同一矩阵 $D$ 的幂，绝对收敛，故无次序问题。这里不要求在任意大 $\varepsilon$ 时选择对数的某个分支。

**定理 24.1（交换子项）。** 定义 $[A,B]=AB-BA$。则
$$
       B_\varepsilon=-\bar H+\varepsilon K+O(\varepsilon^2),
             \qquad K=\frac12\int_{0<s<t<1}[H(t),H(s)]\,ds\,dt .
 \tag{24.2}
$$
$K$ 斜 Hermitian；在完整周期时刻 $t=m\varepsilon$，真实传播矩阵严格为 $e^{tB_\varepsilon}$。

**证明。** 在 (24.1) 中设 $D=M_\varepsilon-I$，保留 $\log(I+D)=D-D^2/2+O(\|D\|^3)$。$D^2$ 的首项为 $\varepsilon^2\bar H^2$，而
$$
       \bar H^2
        =\int_{0<s<t<1}\bigl[H(t)H(s)+H(s)H(t)\bigr]\,ds\,dt ,
$$
因为把单位方形分为两个三角区后交换第二个区域的变量，矩阵的顺序不能随意改。剩下恰是 (24.2) 的积分，且 Hermitian 矩阵的交换子取伴随后变负。传播矩阵满足合成律，周期性给 $U_\varepsilon(m\varepsilon,0)=M_\varepsilon^m$，用对数等式即得最后关系。$\square$

有效矩阵的首阶 $\varepsilon K$ 不直接贡献范数平方的导数：对任意向量 $x$，$\operatorname{Re}(x^*Kx)=0$。它仍能改变状态方向，所以不能据此省略它。对于前半周期 $H_1$、后半周期 $H_2$，只有跨两个半周期的三角区贡献，
$$
                            K=[H_2,H_1]/8 .
 \tag{24.3}
$$
相反切换顺序给负的这个矩阵。乘回 $\varepsilon$ 得每周期的生成元修正阶数，再乘周期长度才是单周期传播的二阶差。

## 24.2　起始相位改变哪个量

固定相位 $r\in[0,1]$，令 $V_\varepsilon(r)=U_\varepsilon(\varepsilon r,0)$，并记 $B_{\varepsilon,r}=\varepsilon^{-1}\log U_\varepsilon(\varepsilon(r+1),\varepsilon r)$（对小 $\varepsilon$ 仍是同一幂级数对数）。由于 $U_\varepsilon(\varepsilon(r+1),\varepsilon)=V_\varepsilon(r)$，一期矩阵为
$$
    U_\varepsilon(\varepsilon(r+1),\varepsilon r)
              =V_\varepsilon(r)M_\varepsilon V_\varepsilon(r)^{-1}.
$$
$\log$ 与这一相似变换可交换，因为幂级数中每一项都满足该性质。因此两种取样相位的精确周期生成元相似。写 $A_r=\int_0^r H(u)\,du$，则 $V_\varepsilon(r)=I-\varepsilon A_r+O(\varepsilon^2)$，余项对 $r$ 一致。对生成元相似式展开，
$$
          B_{\varepsilon,r}=-\bar H+\varepsilon
                            \bigl(K+[A_r,\bar H]\bigr)+O(\varepsilon^2).
 \tag{24.4}
$$
一阶平均不变，交换子修正会随相位变。这不是同一系统有两种可相互矛盾的观测规律，而是周期初始状态的相位基准变了；两套矩阵精确相似。

## 24.3　把快周期安排成时间镜像

若 $H(1-r)=H(r)$ 几乎处处成立，则 (24.2) 的交换子积分为零：变换 $(s,t)\mapsto(1-t,1-s)$ 保持三角域和测度，却交换了两项矩阵，积分等于其负。更强的是，在这种镜像条件下，任意 $\varepsilon>0$ 的 $M_\varepsilon$ 都是正定 Hermitian 矩阵。设 $F_\varepsilon=U_\varepsilon(\varepsilon/2,0)$，后半周期的有序积分经时间反射成为前半周期有序积分的逆序乘积；由于每个矩阵 Hermitian，这恰给 $U_\varepsilon(\varepsilon,\varepsilon/2)=F_\varepsilon^\ast$。从而 $M_\varepsilon=F_\varepsilon^\ast F_\varepsilon$，可逆性由有限线性演化得出。

**例：不改平均值，只改排列。** 用 $H_1$ 运行前、后两个四分之一周期，中间半周期用 $H_2$。平均仍是 $(H_1+H_2)/2$；每周期传播为
$$
       e^{-(\varepsilon/4)H_1}
       e^{-(\varepsilon/2)H_2}
       e^{-(\varepsilon/4)H_1}.
$$
即便 $H_1,H_2$ 不交换，镜像性仍保证 $K=0$。此时在完整周期取样，$-\bar H$ 已能把有效生成元逼近到 $O(\varepsilon^2)$；若要逼近任意时刻，则还有[下一章](25_periodic_micromotion_and_uniform_long_time_correction.md)将要显式补回的周期内小运动。

## 习题

<div data-mb-exercise="ch24-ex01">

**24.1　两次切换的实际矩阵。** 取例23.4 的两个投影，计算 (24.3) 的 $K$，并用第23章的精确 $U_{12}-U_{21}$ 核对符号与系数。

</div>

<div data-mb-exercise="ch24-ex02">

**24.2　开始相位选在半周期。** 对任一半周期为 $H_1,H_2$ 的周期，令 $r=1/2$。由 (24.4) 求 $K_r$，与直接交换先后顺序的式子比较。

</div>

<div data-mb-exercise="ch24-ex03">

**24.3　三段顺序权重。** 若一个周期按顺序在 $H_1,H_2,H_3$ 各自保持相对时长 $a_1,a_2,a_3>0$、总和为一，直接从 (24.2) 写出所有交换子项。反转三个时间段但不改变每个时长后怎样改变？

</div>

<div data-mb-exercise="ch24-ex04">

**24.4　镜像周期为何不意味着精确平均。** 取 $H_1,H_2$ 为例23.4 的两个投影，用 24.3 节的镜像排列。写出精确单周期迹与平均模型单周期迹在 $\varepsilon$ 中的关系，检查它们并非恒等。（可化到两个指数迹的 Taylor 展开。）

</div>

<div data-mb-exercise="ch24-ex05">

**24.5　体积衰减未变。** 利用行列式求导证明 $\operatorname{tr}B_\varepsilon=-\operatorname{tr}\bar H$，其中 $\varepsilon$ 足够小。说明这与 $K$ 是交换子积分如何相符。

</div>

[查看习题解答](SOLUTIONS.md#第二十四章)
