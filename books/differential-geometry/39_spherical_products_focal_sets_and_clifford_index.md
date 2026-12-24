# 第三十九章　从一族球面乘积中找出极小成员，为什么能精确数出负变分方向

前一章把单位球面内仅有两个不同常主曲率的超曲面分类为球面乘积。现在沿着它的法向移动，两个球因子的半径会一增一减，什么时候整个超曲面的面积停止变化？到达焦点又会塌掉哪一个因子？最重要的是，在这个极小成员上不仅能沿法向改变半径，还可让不同位置以不同幅度变形；我们利用乘积 Laplace 谱把所有不稳定方向和零方向逐个数清楚。

## 39.1 两个焦集与沿法向变化的半径

固定 $p,q\ge1$，$n=p+q$。将两个半径参数化为 $r=\cos\alpha,s=\sin\alpha$，$0<\alpha<\pi/2$。乘积的位置和法向写为

$$
x=(\cos\alpha\,u,\ \sin\alpha\,v),\qquad
\nu=(\sin\alpha\,u,\ -\cos\alpha\,v),
$$

其中 $u\in S^p(1),v\in S^q(1)$。球面沿单位法向的指数映射是 $x_t=\cos t\,x+\sin t\,\nu$，直接合并三角函数给

$$
\boxed{x_t=(\cos(\alpha-t)\,u,\ \sin(\alpha-t)\,v).}
\tag{39.1}
$$

在 $\alpha-\pi/2<t<\alpha$ 两系数皆正，故仍是正交球面乘积的光滑嵌入；微分在两个因子上的系数分别为 $\cos(\alpha-t)/\cos\alpha$、$\sin(\alpha-t)/\sin\alpha$。这与[常曲率法向 Jacobi 场公式](36_space_form_parallel_jacobi_and_surface_tubes.md)的 $h_\kappa(t)=\cos t-\kappa\sin t$ 完全一致，因为起始主曲率是 $-\tan\alpha,\cot\alpha$。

在 $t=\alpha$ 时，第二因子塌缩，映射像为第一个环境子空间中的单位 $p$ 球，微分核维数为 $q$；在 $t=\alpha-\pi/2$ 时第一因子塌缩，像为单位 $q$ 球，核维数为 $p$。这两者是该正半径平行族的焦集边界。它们并非普通的小半径光滑平行超曲面，不能再直接用非退化面积密度解释成原维数的曲面面积。

## 39.2 极小成员恰为该平行族的最大面积成员

令 $\omega_k$ 是单位 $k$ 球面积，乘积面积为

$$
\mathcal A(\alpha)=\omega_p\omega_q
(\cos\alpha)^p(\sin\alpha)^q .
$$

对数一阶导数为

$$
(\log\mathcal A)'=-p\tan\alpha+q\cot\alpha,
$$

正是以第 39.1 节法向的主曲率和（$t$ 对应 $\alpha$ 递减时，面积变分负号与形算子约定一致）。故面积在这一族的驻点等价于主曲率和为零，即超曲面极小。唯一驻点满足

$$
\tan^2\alpha_0=q/p,\qquad
\boxed{r_0^2=p/n,\quad s_0^2=q/n.}
\tag{39.2}
$$

而对数面积二阶导数为 $-p\sec^2\alpha-q\csc^2\alpha<0$，面积在两端趋零，所以极小成员反而是整个一参数平行族里的唯一最大面积成员。在驻点，二阶导数明确为

$$
(\log\mathcal A)''(\alpha_0)=-2n,\qquad
\mathcal A''(\alpha_0)=-2n\,\mathcal A(\alpha_0).
\tag{39.3}
$$

因而常数幅度的法向变形已能降低面积。名称中的“极小”指面积的一阶驻点，不保证二阶稳定。接下来还会有其他非恒定的负方向，(39.3) 只检验了其中一个。

## 39.3 变幅度的法向扰动给出完整 Jacobi 型

对闭合极小成员，以任意光滑实函数 $f$ 给出法向速度，取显式变分

$$
X_t=\cos(tf)x+\sin(tf)\nu.
$$

对切向量求导，

$$
dX_t(Z)=
(\cos(tf)I-\sin(tf)S)Z+
t\,df(Z)(-\sin(tf)x+\cos(tf)\nu).
$$

两项互相正交，后一向量的环境长度为 $|t\,df(Z)|$。因此以原度量的正交基记其度量矩阵，有展开

$$
g_t=I-2tfS+
t^2\big(f^2(S^2-I)+df\otimes df\big)+O(t^3).
$$

用 $\sqrt{\det g_t}$ 的二阶行列式展开，面积密度为

$$
1-t f\operatorname{tr}S
+\frac{t^2}{2}
\left(
|\nabla f|^2+f^2[(\operatorname{tr}S)^2-|S|^2-n]
\right)+O(t^3).
$$

极小性使 $\operatorname{tr}S=0$，积分并取二阶导数即完整法向面积二次型

$$
Q(f)=\int_M\left(|\nabla f|^2-(|S|^2+n)f^2\right)\,d\mu.
\tag{39.4}
$$

在极小乘积 (39.2) 上，$|S|^2=p(s_0^2/r_0^2)+q(r_0^2/s_0^2)=p+q=n$，故 $Q(f)=\int(|\nabla f|^2-2nf^2)$。若取 $f=1$，就得到 (39.3) 的 $-2n\mathcal A$，两种独立计算核对一致。

定义法向面积指标为该二次型严格负定子空间的最大维数，零度为 Jacobi 算子 $\Delta+2n$ 的核维数（这里使用 $\Delta=\operatorname{div}\nabla$ 的非正谱号）。这次曲面闭合，不涉及无穷远的可积条件或边界条件。

## 39.4 乘积 Laplace 谱给精确指标和零度

在半径 $r$ 的 $p$ 球上，$-\Delta$ 的本征值为 $\ell(\ell+p-1)/r^2$，$\ell=0,1,\ldots$。这是球谐函数的基本谱公式：环境齐次调和多项式写为 $\rho^\ell Y_\ell(u)$，代入极坐标 Laplace 公式给对应特征值；齐次多项式可拆成调和齐次多项式乘半径偶次幂（可用 Laplace 算子及次数归纳，$\Delta(\rho^{2j}H_k)=2j(2k+p+2j-1)\rho^{2j-2}H_k$），而多项式限制在球面上稠密，所以这些本征函数系完备。零阶空间是一维常值，一阶为 $p+1$ 个坐标函数。在乘积上，Laplace 算子为两因子的和，两个完备球谐基的张量积给完整谱。

对极小半径 (39.2)，

$$
\Lambda_{\ell,k}=
\frac{n}{p}\ell(\ell+p-1)+
\frac{n}{q}k(k+q-1),\qquad \ell,k\ge0 .
\tag{39.5}
$$

所以 $Q$ 的符号由 $\Lambda_{\ell,k}-2n$ 决定。对 $(\ell,k)$ 逐级核对：

- $(0,0)$ 的特征值零，对应一维负方向。
- $(1,0)$ 和 $(0,1)$ 的特征值都是 $n$，分别贡献 $p+1$ 与 $q+1$ 维负空间。
- $(1,1)$ 的特征值恰为 $2n$，贡献 $(p+1)(q+1)$ 维核。
- 若 $\ell\ge2$，第一项至少 $2n(p+1)/p>2n$，若 $k\ge2$ 同理；这些方向都严格正。

由于本征函数系完备且二次型对不同模正交，以上列举给完整的指标及零度：

$$
\boxed{\operatorname{ind}(M)=n+3,\qquad
\operatorname{nul}(M)=(p+1)(q+1).}
\tag{39.6}
$$

核中的双一次坐标函数还可直接由环境旋转看出：对任意 $(p+1)\times(q+1)$ 实矩阵 $B$，混合两个固定子空间的无穷小旋转在 $(ru,sv)$ 处速度为 $(sBv,-rB^{\mathsf T}u)$，其法向分量与 $\nu=(su,-rv)$ 内积恰为 $u^{\mathsf T}Bv$。所有此类函数张成上述乘积一阶、一阶的核，维数正合。这个计算解释了零方向来自何处，又不会将环境刚性旋转误计为能降低面积的负方向。对最熟悉的 $p=q=1$ 的 Clifford 环面，$n=2$，指标五、零度四，正是一般公式的最小维情形。

## 习题

<div data-mb-exercise="ch39-ex01">

**练习 39.1。** 取 $p=1,q=3$、$\alpha=\pi/6$ 的球面乘积，求正负方向最近的焦参数与两焦集维数。初始乘积是否已经极小？

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2。** 对 $p=2,q=3$，求极小成员的两半径、两主曲率及其平方和 $|S|^2$，并计算常数法向速度的二阶面积变分与原面积之比。

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3。** 对极小 $S^2(r)\times S^3(s)$，用 (39.5) 明确计算 $\Lambda_{1,0},\Lambda_{0,1},\Lambda_{1,1},\Lambda_{2,0},\Lambda_{0,2}$，求面积指标及零度。

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4。** 若在 (39.4) 中取第一因子的一个坐标函数 $f=u_1$，证明 $Q(f)=-n\int f^2$。若改为 $f=u_1v_1$，则 $Q(f)$ 如何变化？

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5。** 对任意 $p,q\ge1$ 的极小乘积，证明 (39.6) 的零度也可由所有跨两个环境因子平面的无穷小旋转得到。为什么同一个环境子空间内部的旋转不给新的法向核方向？

</div>

[查看本章题解](SOLUTIONS.md#第三十九章)
