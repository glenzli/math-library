# 第八十二章　运动中的第二基本形式怎样满足热方程

曲线缩短流的曲率演化有一个扩散项和一个三次反应项。高维超曲面不只拥有一个曲率，还要追踪不同主方向之间的关系。上一章沿弧长微分与时间不交换；在这里，相似的困难来自抬起一个张量指标时所用的度量也在变。把随时间改变的形算子作为未知量，可以得到精确的标量平方演化，并控制曲率的相对大小。

## 82.1 先区分协变第二基本形式与形算子

设 $F_t:M^m\to\mathbb R^{m+1}$ 为双侧光滑超曲面的法向平均曲率流，采用第八十章的迹规范。取时空光滑单位法向 $n$，写
$$
 h_{ij}=\langle D_iF_j,n\rangle,\quad A^i{}_j=g^{ik}h_{kj},
 \quad H=\operatorname{tr}A,\quad S=\operatorname{tr}(A^2)=|h|^2 .
$$
这里 $F_i=\partial_i F$，标量 $H$ 可以为负，$\partial_tF=Hn$。根据 (80.2) 前的度量演化，有
$$
 \partial_tg_{ij}=-2H h_{ij},\qquad
 \partial_tg^{ij}=2H g^{ik}g^{j\ell}h_{k\ell} .
$$
后式来自对 $g^{ik}g_{kj}=\delta^i_j$ 求时间导数。又由 $\langle n,F_i\rangle=0$ 和 $|n|=1$ 得
$$
 \langle n_t,F_i\rangle=-\partial_i H,\qquad n_t=-dF(\nabla H).
$$

在时间固定的坐标中求 $h_{ij}$ 的时间导数。由 $D_j n=-dF(A\partial_j)$，环境的普通导数交换给
$$
 \begin{aligned}
 \partial_t h_{ij}
 &=\langle D_iD_j(Hn),n\rangle+\langle D_iF_j,n_t\rangle\\
 &=\partial_i\partial_j H-H\langle D_i n,D_j n\rangle
                                            -\Gamma^k_{ij}\partial_k H\\
 &=(\nabla^2 H)_{ij}-H(h^2)_{ij},
 \end{aligned}
 \tag{82.1}
$$
其中 $(h^2)_{ij}=h_{ik}g^{k\ell}h_{\ell j}$；第二行用 $\langle D_iD_jn,n\rangle=-\langle D_i n,D_jn\rangle$ 及 Gauss 分解 $D_iF_j=\Gamma^k_{ij}F_k+h_{ij}n$。再给 $A=g^{-1}h$ 求导，不能遗失逆度量的导数，得到
$$
 \partial_t A=(\nabla^2 H)^\sharp+HA^2 .
 \tag{82.2}
$$
两式二次项的符号相反，因为抬指标并不是固定的线性映射。

## 82.2 非极小的 Simons 公式

第七十章的导数交换未必要求极小。取一点的法正交标架且在那里令 $h_{ij}=\lambda_i\delta_{ij}$；由 Codazzi，$\sum_k\nabla_kh_{kj}=\nabla_j H$。因此 (70.2) 的计算在 Euclidean 环境中变为
$$
 \begin{aligned}
 (\Delta h)_{ij}
  &=(\nabla^2 H)_{ij}
      +\sum_k\big[-h(R(e_k,e_i)e_k,e_j)
                    -h(e_k,R(e_k,e_i)e_j)\big].
 \end{aligned}
$$
曲率采用第十章符号，Gauss 方程在这个标架中给 $R(e_k,e_i)e_j=\lambda_k\lambda_i(\delta_{ij}e_k-\delta_{kj}e_i)$。和式的非对角项为零，对角第 $i$ 项为
$$
 \sum_k\lambda_k\lambda_i(\lambda_i-\lambda_k)
 =H\lambda_i^2-S\lambda_i .
$$
所以通过任意一点的对角化得到张量公式
$$
 \Delta h=\nabla^2H+Hh^2-Sh.
 \tag{82.3}
$$
当 $H=0$ 时正好成为 Euclidean 极小超曲面的式 (70.2)。把 (82.3) 抬起一个指标，用固定时刻的度量相容性，和 (82.2) 消去 Hessian：
$$
 \boxed{(\partial_t-\Delta) A=SA.}
 \tag{82.4}
$$
此处比较的是固定参数域上的混合张量 $A$；粗 Laplace 每一时刻使用自己的联络。

## 82.3 两个标量的演化

因为张量取迹不再需要额外的度量因子，从 (82.4) 立即有
$$
 (\partial_t-\Delta)H=SH .
 \tag{82.5}
$$
第二个不变量为 $S=\operatorname{tr}(A^2)$。用迹的循环性、联络的乘积规则及 (82.4) 得
$$
 \begin{aligned}
 \partial_t S&=2\operatorname{tr}(A\partial_t A),\\
 \Delta S&=2\operatorname{tr}(A\Delta A)+2|\nabla A|^2,\\
 \boxed{(\partial_t-\Delta)S=2S^2-2|\nabla A|^2 .}
 \end{aligned}
 \tag{82.6}
$$
其中 $|\nabla A|^2=\sum_k\operatorname{tr}((\nabla_{e_k}A)^2)$，每个 $\nabla_{e_k}A$ 为自伴变换，故这确为非负平方范数。球面内缩的精确模型上，$H=m/r$（选向内法向），$S=m/r^2$，空间上 $\nabla A=0$。由 $r'=-m/r$ 算得 $H_t=m^2/r^3=SH$ 及 $S_t=2m^2/r^4=2S^2$，两式同时取等于纯反应项。

## 82.4 控制相对曲率，而非曲率本身

若 $M$ 紧闭且初始 $H>0$，则在给定的光滑流上 $H$ 保持严格正：先在任意紧时间段取 $C>\max S$，对 $e^{-Ct}H$ 使用第八十一章的负最小值反证，得到 $H\ge0$；继而由 (82.5) 得 $H_t-\Delta H=SH\ge0$，所以最小值不下降。可以定义
$$
 Q=\frac{S}{H^2}.
$$
设 $L=\partial_t-\Delta$。把 $L(H^{-2})=-2SH^{-2}-6H^{-4}|\nabla H|^2$ 与 (82.6) 代入乘积公式，反应项 $2S^2/H^2$ 彼此抵消：
$$
 LQ=-\frac{2|\nabla A|^2}{H^2}-\frac{6S|\nabla H|^2}{H^4}
                       +\frac4{H^3}\langle\nabla S,\nabla H\rangle .
$$
利用 $\nabla S=2\langle A,\nabla A\rangle$，逐项配成
$$
 \boxed{
 (\partial_t-\Delta)Q
 =\frac2H\langle\nabla H,\nabla Q\rangle
     -\frac2{H^4}|H\nabla A-A\otimes dH|^2 .
 }
 \tag{82.7}
$$
在空间最大处 $\nabla Q=0$，余项非正；用与 (80.4) 同样的时空最大值反证（先减去 $\epsilon t$）便有
$$
 \max_M Q(t)\le\max_M Q(0).
$$
这不是曲率的绝对上界：正在收缩的球面就有 $Q=1/m$ 恒定，而 $S$ 发散。它控制的是各方向弯曲的比例。

对 $m\ge2$，Cauchy–Schwarz 给 $Q\ge1/m$。如果某个主曲率 $\lambda_1\le0$，其余项的和为 $H-\lambda_1\ge H>0$，故
$$
 S\ge\sum_{i=2}^m\lambda_i^2
    \ge\frac{(H-\lambda_1)^2}{m-1}\ge\frac{H^2}{m-1}.
$$
因此初始每点都有 $Q<1/(m-1)$ 的紧闭流，在后续已有光滑时间内也严格如此，且所有主曲率始终为正。等号阈值不能改成非严格后仍自动推出严格正性，例如圆柱 $S^{m-1}\times\mathbb R$ 的一个主曲率为零，其 $Q$ 正是 $1/(m-1)$。本节不从这些夹逼恒等式直接推断奇异极限的全局形状，那还需要进一步的估计。

## 习题

<div data-mb-exercise="ch82-ex01">

**练习 82.1。** 取向内单位法向的半径 $r(t)$ 的缩小球面，固定单位球的角坐标，直接计算 $g_{ij},h_{ij},A^i{}_j$ 及其时间导数，并核对 (82.1)、(82.2) 的二次项符号。

</div>

<div data-mb-exercise="ch82-ex02">

**练习 82.2。** 从 (82.5) 证明 $(\partial_t-\Delta)H^2=2SH^2-2|\nabla H|^2$，结合 (82.6) 写出 $|\mathring h|^2=S-H^2/m$ 的演化。若 $M$ 紧闭且初始 $\mathring h=0$ 处处成立，证明这一条件在光滑区间内保持。

</div>

<div data-mb-exercise="ch82-ex03">

**练习 82.3。** 对 (82.7) 在紧闭流上给出初始比值上界的严格最大原理证明。特别说明若梯度漂移项符号未知，为什么最大值证明不受其影响。

</div>

<div data-mb-exercise="ch82-ex04">

**练习 82.4。** 设 $m\ge2$，$H>0$。若 $Q\le1/(m-1)$，证明所有主曲率非负，并刻画存在零主曲率时的全部主曲率列表。再用 Euclidean 圆柱说明这个列表确实实现。

</div>

<div data-mb-exercise="ch82-ex05">

**练习 82.5。** 若某个空间时刻有 $S=H^2/m$ 处处成立，证明该时刻 $A=(H/m)I$。若该时刻 $M$ 连通且 $m\ge2$，由 Codazzi 推出 $H$ 为常数；若还紧闭且 $H>0$，证明其像为一个半径 $m/H$ 的完整圆球。

</div>

[查看本章题解](SOLUTIONS.md#第八十二章)
