# 第三十章　给晶格一个保面积形变，全部 Gaussian 壳层怎样共同产生变分

上一章固定了三种立方晶格的位置，再比较它们的 Gaussian 和。本章改变问题：如果让晶格的形状在密度不变的条件下连续变化，Gaussian 和在哪些方向上先增加、先减少？最近邻长度不一定足以回答这件事，因为形变影响全部格点。以下以平面晶格为主，推导精确的一、二阶变分，并用壳层的转动对称性简化它们。这样下一章便能在任意 Gaussian 尺度下严格区分方格与三角格的局部几何性质。

## 30.1　保面积形变的参数和 Gaussian 和

设 $\Lambda=B\mathbb Z^2$ 是平面晶格，$B$ 为可逆实二阶矩阵，选择定向基使 $\det B=1$。固定 $t>0$，依第二十八章记
$$
 \Theta_\Lambda(t)=\sum_{v\in\Lambda}e^{-\pi t|v|^2},\qquad a=\pi t.
$$
若 $E$ 是实对称矩阵且 $\operatorname{tr}E=0$，则
$\Lambda_s=e^{sE}\Lambda$ 的任意基本胞面积均为一，因为
$\det e^{sE}=e^{s\operatorname{tr}E}=1$。这种参数描述拉伸、压缩及其旋转后的组合；不把刚体转动误算为形状改变。

在二维写
$$
 E=\begin{pmatrix}h&k\\k&-h\end{pmatrix},
 \qquad E^2=(h^2+k^2)I.
 \tag{30.1}
$$
事实上任何充分接近恒等矩阵的保面积线性变换 $A$，都有极分解 $A=RP$，其中 $R$ 为旋转，$P$ 对称正定且 $\det P=1$。对角化 $P$ 即可写 $P=e^E$、$\operatorname{tr}E=\log\det P=0$。旋转不影响 Euclidean 长度，所以只需研究这两个局部坐标 $h,k$。坐标的存在不意味着其它晶格与当前晶格不会在远处经不同整数基表示为同一个格。

## 30.2　从逐格点导数到整个级数的 Hessian

记 $F(s)=\Theta_{e^{sE}\Lambda}(t)$。注意
$$
 |e^{sE}v|^2=v^T e^{2sE}v,
 \quad
 \left.\frac{d}{ds}|e^{sE}v|^2\right|_0=2v^TEv,
 \quad
 \left.\frac{d^2}{ds^2}|e^{sE}v|^2\right|_0=4v^TE^2v.
$$

**定理 30.1（等面积 Gaussian 和的一、二阶变分）。** 对上述任意 $\Lambda,t,E$，有
$$
 \begin{aligned}
 F'(0)&=-2a\sum_{v\in\Lambda}(v^TEv)e^{-a|v|^2},\\
 F''(0)&=4a\sum_{v\in\Lambda}
    [a(v^TEv)^2-v^TE^2v]e^{-a|v|^2}.
 \end{aligned}
 \tag{30.2}
$$
两式绝对收敛。特别地，$E\mapsto\Theta_{e^E\Lambda}(t)$ 在对称无迹矩阵空间的原点附近为 $C^2$，(30.2) 第二式是它的 Hessian 二次型。

**证明。** 对单个格点的指数函数应用两次链式法则即得两式的对应求和项。为交换极限与求和，取一个固定的有界小闭邻域 $|s|\le\delta$（或 $(h,k)$ 的小闭圆盘）。矩阵指数、其一二阶导数在该邻域一致有界，且最小奇异值有统一正下界。于是指数项及其前两阶导数的绝对值均不超过
$$
 C(1+|v|^4)e^{-c|v|^2}
$$
的形式，其中 $C,c>0$ 与格点无关。令 $v=Bm,m\in\mathbb Z^2$；可逆性给 $c_1|m|\le|v|\le c_2|m|$，所以上界求和有限。统一支配保证两阶逐项微分和导数连续性，且同一论证适用于二维参数 $(h,k)$ 的混合偏导。证毕。

## 30.3　一阶变分只涉及各壳层的二阶矩

对每一个出现的长度平方 $\lambda>0$，定义壳层
$$
 S_\lambda=\{v\in\Lambda:|v|^2=\lambda\},\qquad
 N_\lambda=|S_\lambda|,\qquad
 M_\lambda=\sum_{v\in S_\lambda} vv^T .
$$
每个壳层都是有限集。若存在保持 $\Lambda$ 的平面转动 $R_\alpha$，其角 $\alpha$ 不是 $\pi$ 的整数倍，则 $R_\alpha M_\lambda R_\alpha^T=M_\lambda$。在平面上，以正交旋转共轭一个实对称非标量矩阵，若矩阵保持不变，则每条不同特征值的一维特征空间均保持不变；而所述转动不存在这样的实直线。因此 $M_\lambda$ 为标量阵，取迹给
$$
 M_\lambda=\frac{N_\lambda\lambda}{2}I .
 \tag{30.3}
$$

**推论 30.2（高对称平面格是全部尺度的驻点）。** 若晶格含这样的转动对称性，则每个壳层分别满足
$$
 \sum_{v\in S_\lambda}v^TEv
     =\operatorname{tr}(EM_\lambda)
     =\frac{N_\lambda\lambda}{2}\operatorname{tr}E=0.
$$
所以任意 $t>0$、任意等面积对称形变方向 $E$ 的一阶变分皆为零。

**证明。** (30.3) 和无迹条件给壳内等式；按有限壳层重排绝对收敛的 (30.2) 便得到 $F'(0)=0$。证毕。

方格具有四重转动，三角格具有六重转动，两者都满足该驻点判据；但驻点不一定是极小点，因为二阶变分还涉及四阶矩。

## 30.4　四次角度谐波决定二阶方向依赖

设 $v=\sqrt\lambda(\cos\theta,\sin\theta)$，由 (30.1) 得
$$
 v^TEv=\lambda(h\cos2\theta+k\sin2\theta),\qquad
 v^TE^2v=(h^2+k^2)\lambda .
$$
于是
$$
 (v^TEv)^2=\frac{\lambda^2}{2}
  [h^2+k^2+(h^2-k^2)\cos4\theta+2hk\sin4\theta].
 \tag{30.4}
$$
写 $C_\lambda=\sum_{v\in S_\lambda}\cos4\theta_v$、$D_\lambda=\sum_{v\in S_\lambda}\sin4\theta_v$，二阶公式成为
$$
 F''(0)=
 2a\sum_{\lambda>0}\lambda e^{-a\lambda}
 \left[N_\lambda(a\lambda-2)(h^2+k^2)
       +a\lambda((h^2-k^2)C_\lambda+2hkD_\lambda)\right].
 \tag{30.5}
$$

**定理 30.3（四阶各向同性下的标量 Hessian）。** 若晶格保持某个转动角 $\alpha$ 且 $e^{4i\alpha}\ne1$，则各壳的 $C_\lambda,D_\lambda$ 均为零，故
$$
 F''(0)=(h^2+k^2)\,2a\sum_{\lambda>0}
 N_\lambda\lambda(a\lambda-2)e^{-a\lambda}.
 \tag{30.6}
$$

**证明。** 转动把壳层置换，故 $\sum_{v\in S_\lambda}e^{4i\theta_v}$ 乘 $e^{4i\alpha}$ 后保持相同。假设使这一复数只能为零。其两实分量正是 $C_\lambda,D_\lambda$，代入 (30.5) 即得结论。证毕。

六重转动满足该四阶判据，四重转动却不满足。方格第一壳角度 $0,\pi/2,\pi,3\pi/2$，有 $C_1=4,D_1=0$。同样大小的轴向拉伸和对角拉伸虽具有相同二阶矩，四阶变分可能符号完全不同。下一章将利用这一差异和倒格对偶证明严格的全尺度局部结论。

## 习题

<div data-mb-exercise="ch30-ex01">

**30.1　有限形变保持面积。** 对 $E=\begin{pmatrix}0&1\\1&0\end{pmatrix}$，直接求 $e^{sE}$，验证行列式恒为一，并计算 $(1,0)$ 的变形长度平方。

</div>

<div data-mb-exercise="ch30-ex02">

**30.2　方格第一壳的两个二阶贡献。** 对 $\Lambda=\mathbb Z^2$，分别令 $(h,k)=(1,0),(0,1)$，只求第一壳对 $F''(0)$ 的贡献，并确定它们在 $a>1$ 时的符号。

</div>

<div data-mb-exercise="ch30-ex03">

**30.3　长方格的一阶驻点条件。** 对矩形 $\Lambda_r=\{(rm,r^{-1}n):m,n\in\mathbb Z\}$、$r>0$，记 $Z(b)=\sum_{m\in\mathbb Z}e^{-b m^2}$、$M(b)=-Z'(b)/Z(b)$。使用 (30.2) 求 $\log\Theta_{e^{sE}\Lambda_r}(t)$ 在 $s=0$ 对轴向形变 $E=\operatorname{diag}(1,-1)$ 的导数，并说明 $r=1$ 时为何为零。

</div>

<div data-mb-exercise="ch30-ex04">

**30.4　六个等角方向的四阶矩。** 在角 $\theta_j=\theta_0+j\pi/3$、$j=0,\ldots,5$ 上取同一长度平方 $\lambda$。直接计算 $\sum_j(v_j^TEv_j)^2$，并用它验证六点壳的 (30.6)。

</div>

<div data-mb-exercise="ch30-ex05">

**30.5　小尺度形变的 Hessian 检验。** 假设一个单位面积平面格的全部壳层满足 (30.3)，且 (30.5) 对所有 $E\ne0$ 严格正。证明该格在忽略整体旋转后的局部形变中是严格极小点，说明仅有非负 Hessian 是否足够。

</div>

[查看本章题解](SOLUTIONS.md#第三十章)
