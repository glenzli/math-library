# 第二十四章　对一个状态做粗粒化，局部信息究竟丢在哪里

两个实验读数有时给出同样的灵敏度，并不是因为实验都读出了整个状态，而是因为恰好保留了参数正在改变的那个方向。若粗粒化后的灵敏度变小，还可以问一个更细的问题：是输出观测量折回输入时，没有对准最优方向，还是连这个折回操作本身也改变了观测量的平方？用第十四章的对称对数导数，可以把这两笔损失分开算。两项各自为非负，因而也能直接从它们读出局部取等的条件。

## 24.1　先将输出上的观测量折回输入

沿用[第十四章](14_symmetric_logarithmic_derivative_and_optimal_measurement.md)的记号：基点是严格正定密度矩阵 $\rho$，方向 $X=X^*$ 且 $\operatorname{Tr}X=0$。其对称对数导数 $L$ 由 $X=(\rho L+L\rho)/2$ 唯一确定，信息为 $\mathcal I_\rho(X)=\operatorname{Tr}(\rho L^2)$。配方给
$$
 2\operatorname{Tr}(XA)-\operatorname{Tr}(\rho A^2)
 =\mathcal I_\rho(X)-\operatorname{Tr}\big[\rho(L-A)^2\big]
 \qquad(A=A^*).
\tag{24.1}
$$
这既给变分式，也给每个非最优观测量的精确缺口。

令 $\Phi(Z)=\sum_j K_j ZK_j^*$，其中 $\sum_j K_j^*K_j=I$。本章只讨论 $\sigma=\Phi(\rho)>0$ 的情况，且 $\Phi$ 不随参数变化；于是输出切向量为 $Y=\Phi(X)$。对任意输出观测量 $B=B^*$，其输入读数对应 $A=\Phi^*(B)=\sum_j K_j^*B K_j$，这里星号是迹配对的伴随。因为 $\Phi$ 保迹，$\Phi^*$ 保单位元。

## 24.2　两个可分别检查的非负项

**定理 24.1（局部信息的精确损失）。** 令 $B$ 为输出 $\sigma,Y$ 的 SLD。记 $A=\Phi^*(B)$，$D=\Phi^*(B^2)-A^2$，则
$$
 \mathcal I_\rho(X)-\mathcal I_\sigma(Y)
 =\operatorname{Tr}\big[\rho(L-A)^2\big]+\operatorname{Tr}(\rho D),
 \qquad D\ge0 .
\tag{24.2}
$$
信息保持当且仅当 $(B\otimes I)V=VL$，其中 $Vx=\sum_j K_j x\otimes e_j$，$\{e_j\}$ 是辅助空间的正交基。

**证明。** 由 $\sum_j K_j^*K_j=I$，$V^*V=I$，而且 $\Phi^*(B)=V^*(B\otimes I)V$。直接展开得
$$
 D=V^*(B\otimes I)(I-VV^*)(B\otimes I)V .
$$
中间是正交投影，所以 $D\ge0$。对输出最优 $B$，$\mathcal I_\sigma(Y)=2\operatorname{Tr}(YB)-\operatorname{Tr}(\sigma B^2)$。把两迹折回输入，得到 $2\operatorname{Tr}(XA)-\operatorname{Tr}(\rho A^2)-\operatorname{Tr}(\rho D)$，再用 (24.1) 即证。严格正定的 $\rho$ 保证两项和为零当且仅当 $L=A$ 且 $D=0$。后一个条件等价于 $(I-VV^*)(B\otimes I)V=0$，即 $(B\otimes I)V=VA$。将两条件合并便得结论。$\square$

第一项衡量一个观测量是否对准输入的最优方向。第二项不是同一笔账：它衡量 $B^2$ 的折回与折回后平方的差。等号只说明指定基点和指定方向的信息没有损失，不说明整族状态都能恢复。

## 24.3　两个常见通道的读法

对丢弃子系统的映射 $\Phi(Z)=\operatorname{Tr}_{B}(Z)$，若输出 SLD 为 $L_A$，则其折回为 $L_A\otimes I_B$，而平方在折回时严格保留。因此损失只剩 $\operatorname{Tr}[\rho(L-L_A\otimes I_B)^2]$。

对去相干映射 $\Phi(Z)=\sum_i P_i ZP_i$，$P_i$ 为一组互不重叠且和为单位元的正交投影。输出的状态和切向量都逐块，因而输出 SLD 也逐块，理由是把它逐块投影仍满足同一方程且解唯一。于是其平方也逐块，故 $D=0$。此时无损当且仅当输入 SLD 本就逐块；若输出恰是一个不反映方向的读数，保住了 $\rho$ 也不保证保住 $X$。

## 习题

<div data-mb-exercise="ch24-ex01">

**24.1　保住纵向，丢掉横向。** 若 $\rho=(I+r\sigma_z)/2$，$X=(a\sigma_x+b\sigma_z)/2$ 且 $|r|<1$，在 $\sigma_z$ 基中去相干。求 (24.2) 的损失和等号条件。

</div>

<div data-mb-exercise="ch24-ex02">

**24.2　两个各自变化的子系统。** 对 $\rho_\theta=\alpha_\theta\otimes\beta_\theta$，两因子都满秩。证明丢弃第二个子系统时，损失恰是第二个状态族自己的 SLD 信息。

</div>

<div data-mb-exercise="ch24-ex03">

**24.3　两笔损失可以同时出现。** 取 $0<\gamma<1$，令 $K_0=\operatorname{diag}(1,\sqrt{1-\gamma})$、$K_1=\sqrt{\gamma}|0\rangle\langle1|$。在输入 $\rho=I/2$、$X=\sigma_x/2$ 时，求 (24.2) 的两项。

</div>

<div data-mb-exercise="ch24-ex04">

**24.4　连续粗粒化两次。** 设两个通道依次作用，三处基点状态都满秩。证明总损失为两步损失之和，说明总损失为零是否允许某步严格丢信息。

</div>

<div data-mb-exercise="ch24-ex05">

**24.5　局部无损与整族可恢复是两件事。** 取 $\alpha_\theta=(I+a\sin\theta\,\sigma_z)/2$、$\beta_\theta=(I+b(1-\cos\theta)\sigma_z)/2$，其中 $0<a<1$、$0<b<1/2$。对 $\alpha_\theta\otimes\beta_\theta$ 丢弃第二因子。验证零点的正信息被保留，并比较 $\theta=0,\pi$，说明整个状态族不能由输出唯一恢复。

</div>

[查看本章题解](SOLUTIONS.md#第二十四章)
