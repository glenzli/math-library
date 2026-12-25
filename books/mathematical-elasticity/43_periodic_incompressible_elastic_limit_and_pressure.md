# 第四十三章　体积变形越来越昂贵，周期弹性极限中的压力从哪里出来

上一章将周期 Lamé 方程精确分成横向和纵向两部分。现在固定剪切模量 $\mu>0$，令另一个 Lamé 常数 $\lambda\ge0$ 趋向无穷，即在能量中对散度施加越来越大的惩罚。这样做会抑制压缩或膨胀的位移，却不意味着原来沿梯度方向的力也可以丢掉：它在极限中由约束压力承担。本章在周期常系数数学模型中构造不可压缩弱问题，给出有限惩罚与约束解的精确误差及最小能量差，并说明压力极限的含义。这里的静态不可压缩约束是线性小应变条件，并非有限形变下体积保持的完整理论。

## 43.1　不可压缩的周期弱平衡

沿用上一章 $d\ge2$ 的单位角周期环面、归一化测度及零均值齐次 Sobolev 约定。固定 $f\in\dot H^{-1}_0$。用 Fourier 乘子 $P_\perp,P_\parallel$ 分别投影到非零波数的横向与纵向空间，记 $f_T=P_\perp f,f_L=P_\parallel f$。这两个投影对所有所用 Sobolev 空间都连续，算子范数至多一。

考虑以下不可压缩问题：寻找 $u_\infty\in\dot H^1_0$ 和零平均标量 $p_\infty\in L^2$，
$$
 -\mu\Delta u_\infty+\nabla p_\infty=f,\qquad
 \operatorname{div}u_\infty=0.
 \tag{43.1}
$$
其中两式以分布意义成立。这里 $p_\infty$ 只在加常数下有规范自由，零平均条件选出唯一代表。

**定理 43.1（周期不可压缩解与压力）。** 该问题有唯一解，非零 Fourier 系数为
$$
 (u_\infty)_k=\frac{P_\perp(k)f_k}{\mu|k|^2},\qquad
 (p_\infty)_k=-i\frac{k\cdot f_k}{|k|^2}.
 \tag{43.2}
$$
并满足
$$
 \|\nabla u_\infty\|_2=\mu^{-1}\|f_T\|_{\dot H^{-1}},
 \qquad
 \|p_\infty\|_2=\|f_L\|_{\dot H^{-1}}.
 \tag{43.3}
$$

**证明。** 由 $k\cdot(u_\infty)_k=0$，位移仅在横向空间。Fourier 方程为 $\mu|k|^2 (u_\infty)_k+ik(p_\infty)_k=f_k$；投影到两个空间，分别解出 (43.2)。横向部分和压力公式分别给出 (43.3)（第二个用 $|P_\parallel f_k|^2=|k\cdot f_k|^2/|k|^2$），保证所需正则性。零模都为零，且每个非零模唯一，证毕。

这也直接给不可压缩位移的变分刻画：记 $V=\{v\in\dot H^1_0:\operatorname{div}v=0\}$，在 $V$ 上最小化
$$
 J_0(v)=\mu\|\varepsilon(v)\|_2^2-\langle f,v\rangle .
$$
因为散度为零，(42.1) 使二次项等于 $\mu\|\nabla v\|_2^2/2$，严格强制正定。任何 $v\in V$ 满足 $\langle\nabla p_\infty,v\rangle=-\int p_\infty\operatorname{div}v=0$，所以 (43.1) 的位移满足该约束变分的一阶条件；平方完成立即说明它是唯一极小点。压力就是无法从无散度测试方向直接读出、但恢复全部力平衡时必须加入的拉格朗日乘子。

## 43.2　有限体积惩罚的位移和压力精确误差

有限 $\lambda\ge0$ 的能量及对应平衡问题沿用 (42.7)、(42.3)。记其唯一零均值解为 $u_\lambda$，定义惩罚压力
$$
 p_\lambda=-\lambda\operatorname{div}u_\lambda.
 \tag{43.4}
$$
采用这个符号时应力写为 $2\mu\varepsilon(u_\lambda)-p_\lambda I_d$，弱平衡为
$-\mu\Delta u_\lambda-\mu\nabla\operatorname{div}u_\lambda+\nabla p_\lambda=f$。它不同于把 $\lambda+\mu$ 全乘在散度上定义的另一种辅助标量；这里固定 (43.4) 来比较真正的体积惩罚压力。

**定理 43.2（不可压极限的精确误差）。** 对所有 $\lambda\ge0$，
$$
 \begin{aligned}
 \|u_\lambda-u_\infty\|_{\dot H^1}
       &=\frac{\|f_L\|_{\dot H^{-1}}}{\lambda+2\mu},\\
 \|\operatorname{div}u_\lambda\|_2
       &=\frac{\|f_L\|_{\dot H^{-1}}}{\lambda+2\mu},\\
 p_\lambda&=\frac{\lambda}{\lambda+2\mu}p_\infty,\qquad
 \|p_\lambda-p_\infty\|_2
       =\frac{2\mu}{\lambda+2\mu}\|p_\infty\|_2.
 \end{aligned}
 \tag{43.5}
$$
因此位移于零平均 $H^1$ 中、压力于 $L^2$ 中均强收敛，且纵向数据非零时误差是一阶 $O(\lambda^{-1})$ 且不能普遍改进该阶。

**证明。** 由 (42.5) 与 (43.2) 相减，得
$$
 (u_\lambda-u_\infty)_k=
            \frac{P_\parallel(k)f_k}{(\lambda+2\mu)|k|^2}.
$$
故 $\dot H^1$ 范数恰是第一式。因为该差纯纵向且 $u_\infty$ 无散度，$|k\cdot(u_\lambda-u_\infty)_k|^2=|k|^2|(u_\lambda-u_\infty)_k|^2$，得到第二式。最后由 (43.4)，
$(p_\lambda)_k=-i\lambda(k\cdot f_k)/((\lambda+2\mu)|k|^2)$，
比较 (43.2) 即得压力关系与其误差。若 $f_L\ne0$，这些精确等式在大 $\lambda$ 时乘 $\lambda$ 后趋于严格正的常数，故阶尖锐。证毕。

特别地，散度趋零却不迫使 $p_\lambda$ 趋零，因为在压力定义中同时乘了 $\lambda$。不可压缩问题把原本由小而仍非零的体积应变承担的部分载荷，转化为精确约束下的压力梯度。

## 43.3　惩罚能量与精确约束能量的差

记 $m_\lambda=\min_{\dot H^1_0}J_\lambda$，$m_\infty=\min_V J_0$。由定义 $m_\lambda\le m_\infty$：不可压缩位移在惩罚泛函中的散度项恰零，且其可行集是全空间的子集。

**命题 43.3（极小能量差的精确式）。**
$$
 m_\infty-m_\lambda=
          \frac{\|f_L\|_{\dot H^{-1}}^2}{2(\lambda+2\mu)} .
 \tag{43.6}
$$
故 $m_\lambda$ 单调不减并趋向 $m_\infty$；若 $f_L\ne0$，则严格递增。对 $\lambda$ 求导有
$$
 \frac{d m_\lambda}{d\lambda}
 =\tfrac12\|\operatorname{div}u_\lambda\|_2^2.
 \tag{43.7}
$$

**证明。** 上一章 (42.9) 给 $m_\lambda=-\|f_T\|_{\dot H^{-1}}^2/(2\mu)-\|f_L\|_{\dot H^{-1}}^2/(2(\lambda+2\mu))$。约束弱解由 (43.2)，其能量即 $m_\infty=-\|f_T\|_{\dot H^{-1}}^2/(2\mu)$（由变分方程取自身测试）。两式相减得 (43.6)，直接求导并用 (43.5) 的第二式得 (43.7)。单调性与极限也从显式式子立即得到。证毕。

这一精确能量差比单独用有界总能量估计散度有所加强：一般有界惩罚能量只提示散度可至多为 $O(\lambda^{-1/2})$ 的大小（在其他项也受控时）；在本章的常系数周期模型，由纵向投影的精确解实际得到 $O(\lambda^{-1})$。不能因此未经独立论证就把这一精确速度推广到任意边界、变系数或非线性弹性问题。

## 43.4　纯梯度载荷和纯无散度载荷的两个极端

**例题 43.4（纯梯度）。** 取二维 $f=\nabla\phi$，$\phi(x,y)=\cos x$，其均值为零。这里 $f_T=0$，所以 $u_\infty=0$，由 (43.1) 得 $p_\infty=\cos x$。有限 $\lambda$ 下，
$$
 u_\lambda(x,y)=\frac{(-\sin x,0)}{\lambda+2\mu},\quad
 \operatorname{div}u_\lambda=-\frac{\cos x}{\lambda+2\mu},\quad
 p_\lambda=\frac{\lambda}{\lambda+2\mu}\cos x.
$$
位移强收敛为零而压力收敛到非零函数，且它的梯度正好平衡全部载荷。

**例题 43.5（纯横向）。** 取二维 $f(x,y)=(0,\cos x)$，$f_L=0$。此时对所有 $\lambda\ge0$，
$u_\lambda=u_\infty=(0,\cos x)/\mu$，$\operatorname{div}u_\lambda=0$，且两个压力均为零。因为该位移本来就满足不可压缩约束，增加体积惩罚不改变解，也不改变最小能量。

任意一般载荷在这个周期常系数模型里可线性拆成这两种情况。因此 (43.5) 的误差只来自无法在零散度空间中引起位移的那个力分量，而不是来自横向位移被过度硬化。这给出了研究更一般不可压缩极限时一个可精确求解的参照模型。

## 习题

<div data-mb-exercise="ch43-ex01">

**练习 43.1。** 给定零均值标量 $\phi\in L^2$，取 $f=\nabla\phi$（分布意义）。用 (43.2) 证明 $u_\infty=0,p_\infty=\phi$ 及 $\|f\|_{\dot H^{-1}}=\|\phi\|_2$。

</div>

<div data-mb-exercise="ch43-ex02">

**练习 43.2。** 对二维 $f(x,y)=(\cos x,\sin x)$，求 $u_\infty,u_\lambda,p_\infty,p_\lambda$，并核对 (43.5) 中的三个范数关系。

</div>

<div data-mb-exercise="ch43-ex03">

**练习 43.3。** 假设 $f_L\ne0$，证明 $(\lambda+2\mu)(u_\lambda-u_\infty)$ 作为整个向量场与 $\lambda$ 无关，并说明用 $\dot H^1$ 强范数衡量时，一阶误差是精确的。

</div>

<div data-mb-exercise="ch43-ex04">

**练习 43.4。** 对例题43.4 求 $m_\infty-m_\lambda$ 和 $\frac{d}{d\lambda}m_\lambda$，并用散度的 $L^2$ 范数核对 (43.7)。

</div>

<div data-mb-exercise="ch43-ex05">

**练习 43.5。** 任取零均值 $f\in\dot H^{-1}_0$，证明 $\lambda\|\operatorname{div}u_\lambda\|_2^2\to0$，但 $\lambda^2\|\operatorname{div}u_\lambda\|_2^2\to\|p_\infty\|_2^2$，解释两者的区别。

</div>
