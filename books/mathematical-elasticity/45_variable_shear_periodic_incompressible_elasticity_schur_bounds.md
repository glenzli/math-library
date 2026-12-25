# 第四十五章　剪切模量随位置变化后，不可压缩弹性的压力误差仍能控制到一阶

第四十四章把二次变分与线性约束的惩罚问题归纳为一个 Schur 补。现在回到周期小应变弹性，但允许剪切模量随位置改变；横向和纵向 Fourier 模态通常不再各自独立。我们不重新寻找一个虚假的逐波数精确解，而用周期 Korn 恒等式和散度的连续右逆来控制 Schur 补的整个谱。最后用只沿一个坐标变化的简单层状数学例子展示变系数压力算子与常系数标量乘子的差别。

## 45.1　周期变系数变分问题及散度右逆

取第四十二章的环面 $\mathbb T^d$（$d\ge2$），归一化积分及零平均 Fourier Sobolev 约定保持不变。令 $\mu(x)$ 为周期可测剪切系数，满足
$$
 0<\mu_{\min}\le\mu(x)\le\mu_{\max}<\infty\quad\text{几乎处处}.
$$
在 $U=\dot H^1_0(\mathbb T^d;\mathbb R^d)$ （范数取 $\|\nabla v\|_2$）及 $Q=L^2_0(\mathbb T^d;\mathbb R)$ 中，令
$$
 a(u,v)=2\int_{\mathbb T^d}\mu(x)\varepsilon(u):\varepsilon(v)dx,
 \qquad Bv=\operatorname{div}v.
 \tag{45.1}
$$
积分记号包含归一化测度。由周期 Korn 恒等式 (42.1)，
$$
 \mu_{\min}\|v\|_U^2\le a(v,v)\le2\mu_{\max}\|v\|_U^2,\qquad
 \|Bv\|_Q\le\|v\|_U .
 \tag{45.2}
$$
更强地，因 $\|Bv\|_2\le\|\nabla v\|_2$，同一恒等式还给
$$
 a(v,v)\ \ge\ \mu_{\min}(\|\nabla v\|_2^2+\|Bv\|_2^2)
          \ \ge\ 2\mu_{\min}\|Bv\|_2^2.
 \tag{45.3}
$$

**命题 45.1（周期散度的等距右逆）。** 任意 $q\in Q$，定义零均值向量场 $Rq$ 的非零 Fourier 系数为
$$
 (Rq)_k=-i\frac{k}{|k|^2}q_k,\qquad k\ne0 .
 \tag{45.4}
$$
则 $Rq\in U$，满足 $BRq=q$ 且 $\|Rq\|_U=\|q\|_Q$。

**证明。** 用 Fourier 符号 $ik\cdot(Rq)_k=q_k$，零均值条件保证没有无法恢复的常数模。而
$\sum_{k\ne0}|k|^2 |(Rq)_k|^2=\sum_{k\ne0}|q_k|^2$，故场属于 $U$ 且具有所述等距性。对实 $q$，共轭对称系数关系也由该乘子保持。证毕。

因此 (45.1) 满足第四十四章抽象框架中的有界强制性及右逆条件，不需要 $\mu$ 有任何额外光滑性。这里的位移仅要求零平均，压力也取零平均以固定规范。给定零平均力泛函 $f\in\dot H^{-1}_0$，用极化及 Lax–Milgram 解释其 Riesz 形式，不需假设存在强的二阶导数。

## 45.2　压力算子的精确谱区间估计

令 $A$ 为 (45.1) 相对于 $U$ 内积表示的有界自伴正定算子，定义 $S=BA^{-1}B^*:Q\to Q$ 如 (44.4)。对给定 $q\in Q$，$A^{-1}B^*q$ 是唯一零平均位移 $w_q$ 满足
$$
 a(w_q,v)=\langle q,Bv\rangle_Q
        \quad(v\in U),\qquad Sq=\operatorname{div}w_q.
 \tag{45.5}
$$
这是压力源诱导的散度响应，而不是直接把 $S$ 误认成 $-\Delta$。

**定理 45.2（变系数剪切下的 Schur 补谱界）。**
$$
 \boxed{\qquad
 \frac1{2\mu_{\max}}\|q\|_2^2
      \le\langle Sq,q\rangle
      \le\frac1{2\mu_{\min}}\|q\|_2^2 .\qquad}
 \tag{45.6}
$$

**证明。** 由引理44.1 的上确界公式，取 $v=Rq$，且由 (45.2)，
$a(Rq,Rq)\le2\mu_{\max}\|Rq\|_U^2=2\mu_{\max}\|q\|_2^2$，分子恰为 $\|q\|_2^4$，给下界。另一方面，对任何 $v\in U$，由 (45.3) 及 Cauchy，
$$
 |\langle q,Bv\rangle|^2
 \le\|q\|_2^2\|Bv\|_2^2
 \le\frac{\|q\|_2^2}{2\mu_{\min}}\,a(v,v).
$$
代入上确界给上界。证毕。

上界中特别出现因子 $2$，这里利用了精确 Korn 恒等式对势散度项的额外控制。如果只使用 (45.2) 的普通强制性，得到的上界为 $1/\mu_{\min}$，尺度正确但不够紧。常系数情形 $\mu_{\min}=\mu_{\max}=\mu$ 时，两端相等，由极化恒等式得 $S=(2\mu)^{-1}I$，恢复上一章的精确参照。

## 45.3　不可压缩极限中的压力、位移和能量

定义对应于剪切能量 $a(u,u)/2$、惩罚项 $\lambda\|\operatorname{div}u\|_2^2/2$ 的变分平衡。精确不可压问题及有限惩罚问题的弱形式分别为
$$
 \begin{aligned}
 a(u_\infty,v)-\int p_\infty\operatorname{div}v\,dx
      &=\langle f,v\rangle,\quad \operatorname{div}u_\infty=0,\\
 a(u_\lambda,v)-\int p_\lambda\operatorname{div}v\,dx
      &=\langle f,v\rangle,\quad p_\lambda=-\lambda\operatorname{div}u_\lambda .
 \end{aligned}
 \tag{45.7}
$$
如 $\mu$ 仅可测，(45.7) 是所需结论的严格弱形式；不要凭这组式子断言应力逐点可微。

**推论 45.3（变系数惩罚的误差界）。** 有
$$
 \begin{aligned}
 \|p_\lambda-p_\infty\|_2
  &\le\frac{2\mu_{\max}}{\lambda+2\mu_{\max}}\|p_\infty\|_2,\\
 \|\operatorname{div}u_\lambda\|_2
  &\le\frac{\|p_\infty\|_2}{\lambda},\\
 \|\nabla(u_\lambda-u_\infty)\|_2
  &\le\frac{2\mu_{\max}}
              {\mu_{\min}(\lambda+2\mu_{\max})}\|p_\infty\|_2,\\
 \|p_\infty\|_2
  &\le 2\frac{\mu_{\max}}{\mu_{\min}}\|f\|_{\dot H^{-1}} .
 \end{aligned}
 \tag{45.8}
$$

**证明。** 由 (45.4) 与 (45.2)，第四十四章的抽象 Hilbert 问题满足全部假设，故 (44.6) 给 (45.7) 的唯一解。把 (45.6) 中 $s_-=1/(2\mu_{\max})$、(45.2) 的 $\mu_-=\mu_{\min}$、$\|B\|\le1$ 代入 (44.8)，得到前三条。最后 $p_\infty=-S^{-1}BA^{-1}f$，此处 $f$ 使用 Riesz 表示，范数为原 $\dot H^{-1}$ 范数；由 $\|S^{-1}\|\le2\mu_{\max}$、$\|B\|\le1$、$\|A^{-1}\|\le1/\mu_{\min}$ 得最后一条。证毕。

这说明在仅假设系数有界、正下界的条件下，压力与位移已得到一阶惩罚强收敛。由 (44.9)，若 $p_\infty\ne0$，阶还不能普遍改善。例如对任意零均值 $\phi\in L^2$、$f=\nabla\phi$，由 (45.7) 立即知道 $u_\infty=0,p_\infty=\phi$，与 $\mu(x)$ 是否常值无关；有限惩罚解却一般非零。

极小能量差也由 (44.10) 给出。利用 (45.6)，函数 $s\mapsto s/(s+\lambda^{-1})$ 在 $s>0$ 递增，故
$$
 \frac{\|p_\infty\|_2^2}{2(\lambda+2\mu_{\max})}
 \le m_\infty-m_\lambda
 \le\frac{\|p_\infty\|_2^2}{2(\lambda+2\mu_{\min})}.
 \tag{45.9}
$$
当剪切系数为常值时，这两端相同；一般情形则给出由系数范围决定的谱上下界。由 (44.11)，其领先项仍为 $\|p_\infty\|_2^2/(2\lambda)$，但下一阶涉及真实 $S^{-1}$，只知道 $\mu_{\min},\mu_{\max}$ 并不足以给出其精确值。

## 45.4　沿一个坐标变化时的加权平均压力响应

为了具体看到常数乘法为何失效，设 $\mu=\mu(x_1)$ 仅随第一坐标变，取零平均压力源 $q=q(x_1)$。考虑 (45.5)。写
$$
 w(x_1)=\frac1{2\mu(x_1)},\qquad
 \overline q_w=\frac{\int w q}{\int w}.
$$
这里积分可取第一坐标的归一化一维积分。

**命题 45.4（单坐标层状压力响应）。** 对这样的 $q$，
$$
 Sq(x_1)=w(x_1)\big(q(x_1)-\overline q_w\big).
 \tag{45.10}
$$

**证明。** 令 $v_1'(x_1)=w(x_1)(q(x_1)-\overline q_w)$。该右侧为 $L^2$ 且平均值为零，所以存在周期 $H^1$ 原函数 $v_1$，取其均值为零。令向量位移 $v(x)=(v_1(x_1),0,\ldots,0)$。唯一非零应变分量为 $\varepsilon_{11}(v)=v_1'$。对任意周期零平均测试场 $z$，
$$
 a(v,z)=\int 2\mu v_1'\partial_1z_1dx
       =\int(q-\overline q_w)\partial_1z_1dx
       =\int q\,\operatorname{div}z\,dx .
$$
最后一步用到常数乘 $\partial_1z_1$ 的周期积分为零，以及对 $j\ge2$，$q(x_1)$ 乘 $\partial_j z_j$ 的积分也为零（可从光滑周期测试函数用密度推广）。因此该 $v$ 满足 (45.5) 的唯一弱解，散度就是所给的 $v_1'$，即 (45.10)。证毕。

**例题 45.5。** 设在第一坐标的两个等长半区间上 $\mu=1,2$，压力源分别为 $q=1,-1$。则 $w=1/2,1/4$，加权均值
$\overline q_w=((1/2)-(1/4))/((1/2)+(1/4))=1/3$。
式 (45.10) 给两个半区间的 $Sq$ 分别为 $1/3,-1/3$，所以 $Sq=q/3$。这个压力方向的 Schur 本征值 $1/3$ 落在 (45.6) 的 $[1/4,1/2]$ 内，并不是把每一点的 $1/(2\mu(x_1))$ 直接乘给该方向。零平均约束导致了额外的加权常数项。

若纯梯度力 $f=\nabla q$，则 $p_\infty=q$，在这个特定方向上 (44.6) 进一步给 $p_\lambda=\frac{\lambda}{\lambda+3}q$、$\operatorname{div}u_\lambda=-q/(\lambda+3)$。这些显式公式只利用该特殊一维压力方向，不代表一般多维变系数问题能逐点恢复相同的比例。

## 习题

<div data-mb-exercise="ch45-ex01">

**练习 45.1。** 给定任意零均值 $q\in L^2$，由 (45.4) 检查 $Rq$ 的实性、散度与梯度范数；说明这为何提供了抽象约束问题的范数为一的右逆。

</div>

<div data-mb-exercise="ch45-ex02">

**练习 45.2。** 若 $\mu_{\min}=1/2,\mu_{\max}=3$，写出 (45.6) 的谱界，以及由 (45.8) 得到的 $\lambda=12$ 时压力误差相对 $\|p_\infty\|_2$ 的上界。

</div>

<div data-mb-exercise="ch45-ex03">

**练习 45.3。** 当 $\mu(x)\equiv\mu_0>0$ 时，从 (45.6) 推出 $S=(2\mu_0)^{-1}I$，再核对 (45.9) 在此时的精确能量差。

</div>

<div data-mb-exercise="ch45-ex04">

**练习 45.4。** 对只依赖 $x_1$ 的剪切系数与零平均压力源，将 (45.10) 代入 $\int Sq$，验证其平均为零；再证明
$\langle Sq,q\rangle=\int w(q-\overline q_w)^2$，说明该算子的正性。

</div>

<div data-mb-exercise="ch45-ex05">

**练习 45.5。** 在两个等长半区间取 $\mu=1,3$、$q=1,-1$，求 $\overline q_w$、$Sq$。若力为 $\nabla q$，求精确不可压压力及有限惩罚压力，并核对 $\operatorname{div}u_\lambda$ 的表达式。

</div>
