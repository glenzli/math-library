# 第三十五章　同样宽的模糊，为什么能有不同的表面能和移动速度

在相机滤镜里，模糊宽度有时可以用一个方差交代；在「先模糊、再取阈值」的轮廓演化里，两个核即使有相同方差，边界也未必朝同一方向以同样速度移动。原因是热流失的总量和阈值附近的局部斜率在读不同的量。这里用几种 Gaussian 的正权混合把两者分开，再用同一个全局阈值精确补回体积，看看需要扣除的是普通平均曲率还是带方向权重的平均。

## 35.1　混合核给出的表面张力和迁移率

沿用上一章的紧 $C^3$ 边界。令 $a_i>0$、$\sum_i a_i=1$，各 $\Sigma_i$ 均为常系数正定矩阵，取有限混合核
$$
 K_t=\sum_i a_i G_{\Sigma_i,t},\qquad u_t=K_t*\mathbf1_E .
$$
对每个矩阵记 $\gamma_i(n)=\sqrt{n^\top\Sigma_i n}$；记其法向条件 Schur 补为 $C_{i,n}$。把表面张力和迁移率（此处选择与单个标准热核同样的时间归一化）分别记为
$$
 \gamma(n)=\sum_i a_i\gamma_i(n),\qquad
 \mu(n)=\left(\sum_i\frac{a_i}{\gamma_i(n)}\right)^{-1}.
 \tag{35.1}
$$
令 $H_\gamma=\operatorname{div}_{\partial E}\nabla\gamma(n)$，仍用外向曲率为正的约定。

**命题 35.1（混合核的速度）。** 在阈值 $1/2+\ell\sqrt t$ 下，沿法向的有符号位移一致为
$$
 s_t(p;\ell)=-t\,\mu(n)\big[H_\gamma(p)+2\sqrt\pi\,\ell\big]+O(t^{3/2}).
 \tag{35.2}
$$

**证明。** 对各成分分别用 (34.3) 并作加权平均：
$$
 u_t(p+s n)=\tfrac12-\frac{1}{2\sqrt{\pi t}}\left[
      s\sum_i\frac{a_i}{\gamma_i(n)}
      +t\sum_i\frac{a_i}{\gamma_i(n)}\operatorname{tr}(C_{i,n}B)\right]+O(t).
$$
后一和为 $t$ 的系数是 $\sum_i a_i H_{\gamma_i}=H_\gamma$，因为各向异性曲率对一齐次函数 $\gamma$ 线性。每个成分在同一条邻近法线上的温度导数均严格为负，远处侧别仍由尾界保证，故混合后阈值同样只穿过一次。求解阈值条件即得 (35.2)。$\square$

这解释了「同协方差不保证同速度」。譬如令 $\Sigma_i=d_i I$，则 $H_\gamma=(\sum_i a_i\sqrt{d_i})H$，$\mu=(\sum_i a_i/\sqrt{d_i})^{-1}$，半阈值是按
$$
 d_{\rm eff}=\frac{\sum_i a_i\sqrt{d_i}}{\sum_i a_i/\sqrt{d_i}}
$$
乘通常的外向平均曲率 $H$ 后向内移动。对等权的 $d_1=1,d_2=4$，$d_{\rm eff}=2$；协方差相同的单个 Gaussian 则须用 $d=5/2$，其速度更快。一般把权重看作一个离散分布，$d_{\rm eff}$ 是按 $a_i/\sqrt{d_i}$ 重新加权后的 $d_i$ 平均。因 $d_i$ 与 $1/\sqrt{d_i}$ 反向排序，它不大于原来的 $\sum_i a_i d_i$，除非各尺度相同。

## 35.2　表面张力与热流失极限是一回事

混合核的归一化非局部边界能定义为
$$
 \mathcal E_t(E)=t^{-1/2}\int_E (1-K_t*\mathbf1_E)(x)\,dx .
$$

**命题 35.2（边界能的方向密度）。** 对上述区域，
$$
 \lim_{t\downarrow0}\mathcal E_t(E)
       =\frac1{\sqrt\pi}\int_{\partial E}\gamma(n)\,dS .
 \tag{35.3}
$$

**证明。** 写 $g(z)=K_1(z)$。核是偶函数且每个成分使用同一个缩放 $\sqrt t$，所以交换两个点后可把热流失写成对称差：
$$
 \mathcal E_t(E)
       =\tfrac12\int_{\mathbb R^d}g(z)\frac{|E\mathbin{\triangle}(E+\sqrt t z)|}{\sqrt t}\,dz .
$$
对固定 $z$，小平移 $\epsilon z$ 在一点造成的一阶法向位移是 $\epsilon\, z\cdot n$；用边界管状坐标积分，即得对称差除以 $\epsilon$ 的极限 $\int_{\partial E}|z\cdot n|\,dS$。同时有 $|E\triangle(E+\epsilon z)|\le\epsilon |z|\,|\partial E|$：先对指示函数作卷积平滑，对光滑函数沿平移方向用微积分基本定理与 $L^1$ 梯度界，再让平滑尺度趋零；梯度的 $L^1$ 范数受其边界变差 $|\partial E|$ 控制。Gaussian 一阶矩有限，故可支配收敛。第 $i$ 个成分的法向投影方差为 $2\gamma_i(n)^2$，绝对值均值为 $2\gamma_i(n)/\sqrt\pi$。把权重与前因子 $1/2$ 放回即为 (35.3)。$\square$

所以 $\gamma$ 表示每单位面积界面的能量权重，而 $\mu$ 来自阈值场在薄层里的法向响应；单次模糊并不用同一个权重刻画这两件事。对更一般的核如何指定表面张力与迁移率，可参见 [Esedoğlu、Jacobs 与 Zhang](https://doi.org/10.1016/j.jcp.2017.02.023)。

## 35.3　只调一个阈值，补的是带迁移率的平均

**定理 35.3（精确体积校正）。** 在非空的上述有界区域上，令
$$
 \bar H_\mu=\frac{\int_{\partial E}\mu(n)H_\gamma\,dS}{\int_{\partial E}\mu(n)\,dS}.
$$
对足够小的 $t$，有唯一的邻近半阈值的精确体积校正参数
$$
 \ell_t=-\frac{\bar H_\mu}{2\sqrt\pi}+O(\sqrt t),
 \qquad
 |E_{t,\ell_t}|=|E| .
 \tag{35.4}
$$
该步的一阶法向速度为 $-\mu(n)(H_\gamma-\bar H_\mu)$。

**证明。** 法向管状坐标的体积元为 $\det(I+sB)\,dS\,ds=(1+O(s))\,dS\,ds$。对 (35.2) 积分得体积差
$$
 |E_{t,\ell}|-|E|
   =-t\left[\int_{\partial E}\mu H_\gamma\,dS+
          2\sqrt\pi\,\ell\int_{\partial E}\mu\,dS\right]+O(t^{3/2}).
$$
余项对有界的 $\ell$ 一致。由于 $\mu$ 处处正且边界总测度非零，取足够大的常数 $A$，在参数 $-\bar H_\mu/(2\sqrt\pi)\pm A\sqrt t$ 处体积差异号。阈值提高使每条法向位移连续并严格下降，故连续、严格单调的体积曲线给唯一的精确根。代回 (35.2) 即得到速度。$\square$

当 $\mu$ 随法向变动时，用曲率的普通平均会漏掉 $\int\mu(H_\gamma-\bar H)$ 这一项，因而一般不能保持体积，甚至在一阶也不行。若核为单个各向同性标准 Gaussian，$\mu=1$、$\gamma(n)=1$，才退回第三十一章的未加权形式。

## 习题

<div data-mb-exercise="ch35-ex01">

**35.1　同方差为何不保同速度。** 对一般正权的各向同性分量 $d_i I$，证明 $d_{\rm eff}\le\sum_i a_i d_i$ 且给出严格不等号的条件。计算 $d_1=1,d_2=9$、权重 $3/4,1/4$ 时两种尺度之比。

</div>

<div data-mb-exercise="ch35-ex02">

**35.2　平直界面没有曲率，也能核对迁移率。** 对半空间写出混合核卷积的法向函数，用其零点导数验证 (35.2) 在 $B=0$ 时的系数。

</div>

<div data-mb-exercise="ch35-ex03">

**35.3　一例普通平均会漏体积。** 以两个边界斑块的首项模型为例，二者有相同面积 $A>0$，分别取 $(\mu,H_\gamma)=(1,1),(2,4)$。计算两种平均，并比较用错平均得到的总首项体积变化。

</div>

<div data-mb-exercise="ch35-ex04">

**35.4　所有协方差矩阵成同一比例时。** 若 $\Sigma_i=d_i\Sigma_0$，证明初始椭球 $E=\Sigma_0^{1/2}B_R$ 在每个足够小的精确体积校正步后完全不变。说明这比一阶位移为零更强。

</div>

<div data-mb-exercise="ch35-ex05">

**35.5　带权平均怎样出现在能量下降中。** 对初始法向速度 $V=-\mu(n)(H_\gamma-\bar H_\mu)$ 的任意光滑比较运动，求其初始体积与各向异性面积变化率。这里要区分连续运动的初始导数和一个有限阈值步的能量差。

</div>

[查看习题解答](SOLUTIONS.md#第三十五章)
