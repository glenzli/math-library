# 第二十七章　无限整格上的热核为何逐点变成高斯剖面

前面的有限图上，扩散最终忘记初值，并趋向有限总质量的均匀分布。把图换成无限整数格后，同样一单位热量会向越来越远的格点散开，而不再有一个正的均匀平衡概率。仍然能够精确描述任一格点在时刻 $t$ 的质量，并研究整个扩散云的空间尺度。本章将从独立的 Poisson 跳跃得到热核，随后在 Fourier 积分中放大低频邻域，证明一个对所有格点同时成立的局部极限定理。这比仅求扩散位置的分布极限更细，也为下一章判断游走是否反复回来提供关键衰减率。

## 27.1　用独立跳跃建立无限格热核

给定整数 $d\ge1$ 和 $\kappa>0$，在 $\mathbb Z^d$ 上考虑各近邻边速率为 $\kappa$ 的连续时间游走。全文使用生成元
$$
 Lf(x)=\kappa\sum_{j=1}^d
     \bigl(f(x+e_j)+f(x-e_j)-2f(x)\bigr).
 \tag{27.1}
$$
这里 $e_j$ 为第 $j$ 个标准单位向量。从原点出发，可令 $2d$ 个独立的 Poisson 过程 $N_j^\pm$ 各有速率 $\kappa$，并取
$$
  X_t=\sum_{j=1}^d(N_j^+(t)-N_j^-(t))e_j .
 \tag{27.2}
$$
短时间 $h$ 内只有一个指定方向跳跃的概率为 $\kappa h+O(h^2)$，至少两次跳跃的概率为 $O(h^2)$，故这一构造的生成元恰为 (27.1)。每个有限时段内的跳跃总数几乎处处有限，无需担心无限格引起爆炸。用 $p_t(x)=\Pr(X_t=x)$ 记热核，平移不变性给出从 $y$ 到 $x$ 的热核为 $p_t(x-y)$。因此 $p_t$ 非负且总和为一，独立增量还给卷积关系
$$
 p_{s+t}(x)=\sum_{y\in\mathbb Z^d}p_s(y)p_t(x-y).
 \tag{27.3}
$$
独立坐标的均值均为零，方差为 $2\kappa t$，即协方差矩阵为 $2\kappa t I_d$。这预示扩散云的半径尺度是 $\sqrt t$，而不是位置跳跃总次数的尺度 $t$。

## 27.2　离散 Fourier 热核的精确表达

**命题 27.1（格点热核的频率积分）。** 定义
$$
 \lambda(\theta)=2\kappa\sum_{j=1}^d(1-\cos\theta_j),
 \qquad \theta\in[-\pi,\pi]^d .
 \tag{27.4}
$$
对任意 $t\ge0$ 和 $x\in\mathbb Z^d$，
$$
 p_t(x)=\frac1{(2\pi)^d}\int_{[-\pi,\pi]^d}
           e^{-t\lambda(\theta)}e^{-i\theta\cdot x}\,d\theta .
 \tag{27.5}
$$
特别地，原点热核是正的频率混合，且 $p_t(x)\le p_t(0)$。

**证明。** 由 Poisson 生成函数及独立性，
$$
 \begin{aligned}
 \mathbb E e^{i\theta\cdot X_t}
 &=\prod_{j=1}^d
 \exp\{\kappa t(e^{i\theta_j}-1)+\kappa t(e^{-i\theta_j}-1)\}\\
 &=e^{-t\lambda(\theta)}.
 \end{aligned}
$$
整数格概率的 Fourier 反演可以在这里直接证明：将 $\mathbb E e^{i\theta\cdot X_t}=\sum_y p_t(y)e^{i\theta\cdot y}$ 代入 (27.5)。由于系数绝对和为一，可以逐项积分；整数频率正交性保留且仅保留 $y=x$。由此得精确表达。对任意 $x$，用积分的绝对值估计得 $0\le p_t(x)\le(2\pi)^{-d}\int e^{-t\lambda}=p_t(0)$。

特别在一维，由偶函数对称得到
$$
 p_t(n)=\frac1\pi\int_0^\pi
    e^{-2\kappa t(1-\cos\theta)}\cos(n\theta)\,d\theta .
 \tag{27.6}
$$
这与半无限格链的正弦核不是同一个边界问题：此处没有吸收端点，每一单位质量永远保留在全格上。

## 27.3　统一局部极限定理

普通的中心极限定理只给出缩放位置在一个固定连续区域中的概率极限。如果只问原点一个格子的质量，缩放后这个格子不断变小，普通弱收敛并不能直接给出其准确主项。利用上述积分却可证明更强的结论。

**定理 27.2（连续时间整格局部极限定理）。** 对固定 $d,\kappa$，当 $t\to\infty$ 时，
$$
 \sup_{x\in\mathbb Z^d}\left|
 t^{d/2}p_t(x)
 -(4\pi\kappa)^{-d/2}
  \exp\left(-\frac{|x|^2}{4\kappa t}\right)
 \right|\longrightarrow0 .
 \tag{27.7}
$$
其中 $|x|$ 为 Euclid 范数。特别有
$$
 p_t(0)\sim(4\pi\kappa t)^{-d/2}.
 \tag{27.8}
$$

**证明。** 令 $u=\sqrt t\,\theta$，并把缩放后原积分域外的频率函数置零：
$$
 a_t(u)=\mathbf1_{\{u\in[-\pi\sqrt t,\pi\sqrt t]^d\}}
         \exp\left(-t\lambda\left(\frac u{\sqrt t}\right)\right).
$$
于是
$$
 t^{d/2}p_t(x)=\frac1{(2\pi)^d}\int_{\mathbb R^d}
                      a_t(u)e^{-iu\cdot x/\sqrt t}\,du.
$$
固定 $u$ 时，由 $1-\cos v=v^2/2+O(v^4)$ 得 $a_t(u)\to e^{-\kappa|u|^2}$。还需一个与 $t$ 无关的可积控制。对 $|v|\le\pi$，凹函数 $\sin$ 在 $[0,\pi/2]$ 上高于端点弦，得 $\sin(|v|/2)\ge |v|/\pi$，因此
$$
 1-\cos v=2\sin^2(v/2)\ge\frac{2v^2}{\pi^2}.
$$
在 $a_t$ 的支撑上，这给出
$$
 0\le a_t(u)\le e^{-(4\kappa/\pi^2)|u|^2}.
$$
支撑外仍满足该不等式。所以支配收敛表明
$$
 \int_{\mathbb R^d}|a_t(u)-e^{-\kappa|u|^2}|\,du\longrightarrow0.
 \tag{27.9}
$$
高斯 Fourier 积分分离成一维积分，给任意 $v\in\mathbb R^d$
$$
 \frac1{(2\pi)^d}\int_{\mathbb R^d}
     e^{-\kappa|u|^2}e^{-iu\cdot v}\,du
 =(4\pi\kappa)^{-d/2}e^{-|v|^2/(4\kappa)}.
$$
例如，一维积分公式由对 $v$ 求导、对 $u$ 分部积分得到一阶微分方程，并用 $v=0$ 的高斯积分固定常数。取 $v=x/\sqrt t$，两个 Fourier 积分之差的绝对值不超过 $(2\pi)^{-d}$ 乘 (27.9) 的左端，此界与 $x$ 无关，故得到 (27.7)。再取 $x=0$ 得 (27.8)。

这个结果的余量是缩放后的统一绝对误差，并不是对所有格点的统一相对误差。很远的尾部，连主高斯项也可能极小，不能任意把误差除以它。相反，只要 $|x|/\sqrt t$ 保持有界，高斯主项有正的统一下界，便可在此区域得到统一相对误差。

## 27.4　坐标方向的速率不同会怎样

若第 $j$ 个方向的两条边速率均改成 $\kappa_j>0$，则坐标仍是独立 Poisson 差，Fourier 符号改为
$$
 \lambda_{\boldsymbol\kappa}(\theta)=
       2\sum_{j=1}^d\kappa_j(1-\cos\theta_j).
$$
正数 $\min_j\kappa_j$ 提供上一证明所需的可积控制，而低频极限是 $\sum_j\kappa_j u_j^2$。相同的积分论证因而给出：

**推论 27.3（各向异性局部极限）。** 当所有 $\kappa_j>0$ 固定时，
$$
 \begin{aligned}
 \sup_{x\in\mathbb Z^d}
 \bigg| t^{d/2}p_t(x)
  -\prod_{j=1}^d(4\pi\kappa_j)^{-1/2}
            e^{-\sum_jx_j^2/(4\kappa_j t)}
 \bigg|\longrightarrow0 .
 \end{aligned}
 \tag{27.10}
$$

**证明。** 在 (27.9) 中把高斯函数替换成 $\exp(-\sum_j\kappa_j u_j^2)$，并用 $\min_j\kappa_j$ 作统一控制，积分差仍趋零。逐坐标作一维高斯 Fourier 积分便得到 (27.10)。协方差矩阵现在为 $\operatorname{diag}(2\kappa_1t,\ldots,2\kappa_dt)$，常数与其相符。

若有某个 $\kappa_j=0$，相应坐标始终固定在零。这时有效扩散维数下降，不能再代入 (27.10) 的乘积常数，因为证明中失去了所有方向的正二次型。只对实际有正速率的坐标应用结论即可。

## 27.5　习题

<div data-mb-exercise="ch27-ex01">

**27.1** 用 (27.2) 求 $X_t$ 的联合特征函数、均值及协方差矩阵，并解释速率 $2d\kappa$ 与单坐标方差率的区别。

</div>

<div data-mb-exercise="ch27-ex02">

**27.2** 利用独立增量证明 (27.3)，再证 $\sum_x p_t(x)^2=p_{2t}(0)$。

</div>

<div data-mb-exercise="ch27-ex03">

**27.3** 证明当 $t\downarrow0$ 时，$p_t(0)=1-2d\kappa t+O(t^2)$，且 $p_t(e_1)=\kappa t+O(t^2)$。为何不能用大时间高斯剖面对 $t$ 近零的情形作同样展开？

</div>

<div data-mb-exercise="ch27-ex04">

**27.4** 若 $x_t\in\mathbb Z^d$ 满足 $x_t/\sqrt t\to v$，求 $p_t(x_t)/p_t(0)$ 的极限。若 $x_t/\sqrt t$ 无界，仅凭 (27.7) 能否推出高斯主项的统一相对误差？

</div>

<div data-mb-exercise="ch27-ex05">

**27.5** 在二维中取 $\kappa_1=1,\kappa_2=4$，由 (27.10) 求原点热核的主项，并求缩放坐标的协方差及高斯等密度曲线的两轴半长比。

</div>

[查看习题解答](SOLUTIONS.md#第二十七章)
