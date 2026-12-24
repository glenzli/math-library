# 第二十章　周期加热时，慢下来的热容去哪了

快速加热主要量到冻结的内部坐标，慢慢加热则让坐标有时间参加平衡。中间的调制速度会让内部响应落后于温度，这份迟到不能用一项实数热容概括。用复数来同时记幅值和相位后，可以分别看见哪些衰减时间随加热显露、损耗怎样保持非负，以及整个损耗谱怎样加回静态热容差。

## 20.1　把内部平衡改成一个有时间尺度的过程

保留上一章的允许坐标 $x$、参考温度 $T_0$、正定 Hessian $K$ 与温度耦合 $b$，记 $\theta=T-T_0$。取一个常数对称正定迁移矩阵 $M$，令内部坐标按 $\dot x=-M f_x$ 放松。在固定温度时，$f$ 的变化率为 $-f_x^{\mathsf T}Mf_x$，不为正。对参考态线性化，得到
$$
\dot x=-M(Kx+b\theta),\qquad
\delta S=\frac{C_{\mathrm{fr}}}{T_0}\theta-b^{\mathsf T}x .
\tag{20.1}
$$
第二式是 $S=-f_T$ 的微分，既包含冻结的温度响应，也包含内部坐标改变后的熵响应。由于其他外部控制固定，$U=f+TS$ 满足 $dU=T\,dS+f_x^{\mathsf T}dx$；在无外功的模型里，热流的一阶项是 $T_0\,\delta\dot S$，而 $f_x^{\mathsf T}\dot x$ 在平衡附近是二阶项。因此也可以用线性热流与温度变化率的比来定义下面的动态热容量。

取正频率 $\omega$，把真实温度变化写为 $\theta(t)=\operatorname{Re}(\widehat\theta e^{\mathrm i\omega t})$。齐次解衰减后，令内部状态用同一频率响应，定义 $C(\omega)=T_0\widehat{\delta S}/\widehat\theta$（非零输入振幅）。置
$$
y=M^{-1/2}x,\qquad A=M^{1/2} K M^{1/2},\qquad d=M^{1/2}b .
$$
于是 $\dot y=-Ay-d\theta$，$A$ 对称正定，周期解满足 $\widehat y=-(A+\mathrm i\omega I)^{-1}d\,\widehat\theta$，从而
$$
C(\omega)=C_{\mathrm{fr}}+T_0 d^{\mathsf T}(A+\mathrm i\omega I)^{-1}d .
\tag{20.2}
$$

## 20.2　不同的放松速度为什么各贡献一项非负损耗

将 $A$ 按其不同的特征值 $\lambda>0$ 分解，记相应投影为 $P_\lambda$，并定义
$$
\Delta C_\lambda=\frac{T_0\|P_\lambda d\|^2}{\lambda}\ge0 .
$$
由 (20.2) 直接得到
$$
C(\omega)=C_{\mathrm{fr}}+\sum_\lambda\frac{\Delta C_\lambda}{1+\mathrm i\omega/\lambda}.
\tag{20.3}
$$
每个 $\lambda$ 的倒数是对应的衰减时间。若 $P_\lambda d=0$，该内部模式可以存在，却不出现在此温度输入和熵读数的组合里。把实部和以正数记录的损耗 $C_{\mathrm{loss}}=-\operatorname{Im} C$ 分开：
$$
\operatorname{Re}C(\omega)=C_{\mathrm{fr}}+\sum_\lambda
          \frac{\Delta C_\lambda}{1+(\omega/\lambda)^2},\qquad
C_{\mathrm{loss}}(\omega)=\sum_\lambda
          \frac{\Delta C_\lambda(\omega/\lambda)}{1+(\omega/\lambda)^2}.
\tag{20.4}
$$
这里损耗前的负号来自选用 $e^{+\mathrm i\omega t}$。由 $\sum_\lambda\Delta C_\lambda=T_0 d^{\mathsf T}A^{-1}d=T_0 b^{\mathsf T}K^{-1}b$，零频极限正是 $C_{\mathrm{rel}}$，高频极限是 $C_{\mathrm{fr}}$。只有一项非零时，损耗在 $\omega=\lambda$ 处达到 $\Delta C_\lambda/2$；这个频率是该项的峰，不是有多项时所有峰都必须出现的位置。

## 20.3　损耗读数与耗散的核对

线性化的内部力为 $Kx+b\theta$，它在瞬时产生的二次耗散记作
$$
D(t)=(Kx+b\theta)^{\mathsf T}M(Kx+b\theta)=\|\dot y(t)\|^2 .
$$
一个周期内，复振幅为 $\widehat u$ 的实谐波的平方平均等于 $\|\widehat u\|^2/2$。由周期解与 (20.3) 得
$$
\overline D=\frac{\omega^2}{2}\|\widehat y\|^2
=\frac{\omega|\widehat\theta|^2}{2T_0}C_{\mathrm{loss}}(\omega)\ge0 .
\tag{20.5}
$$
因此这里的虚部符号不仅约定了画图的方向，也可用二次耗散核对。有限模式的损耗还有一条精确加总关系：
$$
\int_0^\infty C_{\mathrm{loss}}(\omega)\,\frac{d\omega}{\omega}
=\frac{\pi}{2}\sum_\lambda\Delta C_\lambda
=\frac{\pi}{2}(C_{\mathrm{rel}}-C_{\mathrm{fr}}).
\tag{20.6}
$$
每项除以 $\omega$ 后都是 $\Delta C_\lambda\lambda/(\lambda^2+\omega^2)$，积分代入 $\omega/\lambda$ 即得。这个关系针对固定参考态附近的线性、对称耗散模型；跨相变的大幅温度扫动或未给出的其他记忆机制，并不由这份有限谱公式覆盖。

## 习题

[查看本章题解](SOLUTIONS.md#第二十章)

<div data-mb-exercise="ch20-ex01">

**练习 20.1（只放松一个坐标）。** 取 $M=m>0,K=k>0$，温度耦合为非零 $b$。计算动态热容量与损耗峰频率，并与静态 Schur 增量进行对照。

</div>

<div data-mb-exercise="ch20-ex02">

**练习 20.2（两项的最大值不必出现在单项峰位）。** 两个可见衰减率取 $1,4$，且每项的容量权重均为 $\Delta>0$。分别算 $\omega=1,2,4$ 时的总损耗。不能仅用单项的峰就给总损耗定位，为什么？

</div>

<div data-mb-exercise="ch20-ex03">

**练习 20.3（一个内部坐标可以对温度读数隐身）。** 取 $K,M$ 均为正对角矩阵，$b=(b_1,0)^{\mathsf T}$。说明改变第二个坐标的衰减率，是否会改变动态热容量；并说明非零的第二个坐标初始扰动是否仍会衰减。

</div>

<div data-mb-exercise="ch20-ex04">

**练习 20.4（从周期运动直接算二次耗散）。** 对一个坐标，温度振幅为实数 $\Theta$，参数为 $k,m,b,T_0$。先解出 $y$ 的周期振幅，再从 $\overline{\dot y^2}$ 核对 (20.5)。

</div>

<div data-mb-exercise="ch20-ex05">

**练习 20.5（仪器只覆盖一个有限频带）。** 对 $0<\omega_1<\omega_2<\infty$，计算 $\int_{\omega_1}^{\omega_2}C_{\mathrm{loss}}(\omega)\,d\omega/\omega$。若确有非零温度耦合，该积分是否能直接等于 (20.6) 的完整谱积分？

</div>
