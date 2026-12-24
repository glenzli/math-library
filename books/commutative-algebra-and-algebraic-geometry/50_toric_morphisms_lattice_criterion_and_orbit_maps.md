# 第五十章　环面簇的扇面态射：格映射何时延拓到边界

前三十九、四十章从锥和单项式环构造正规环面簇，并把边界轨道与扇面的锥对应起来。现在的问题是：两个稠密环面之间给定一个群同态，是否能延拓到完整环面簇？边界正则性可能在某些方向失效；本章用锥之间的包含关系给出充要条件，证明它既控制仿射图上的坐标环映射，也控制每条边界轨道的像。

## 50.1 扇面粘合与分离性

设 $N$ 为有限秩自由阿贝尔群，$M=\operatorname{Hom}(N,\mathbb Z)$ 为对偶格，配对写为 $\langle m,v\rangle$。令 $\Sigma$ 为有限有理强凸扇面，即锥两两的交为各自的面，而且包含所有面的扇面。对 $\sigma\in\Sigma$，定义
$$
 S_\sigma=\sigma^\vee\cap M,\qquad
 U_\sigma=\operatorname{Spec}k[S_\sigma].
$$
按四十章的局部化公式，公共面 $\rho=\sigma\cap\tau$ 给开图 $U_\rho$，将各 $U_\sigma$ 沿这些公共开图粘合得到 $X_\Sigma$。由于所有图含同一个稠密环面 $T_N=\operatorname{Spec}k[M]$，且坐标环为 Laurent 环的子环，所得概形整、有限型且各图的函数域与环面的函数域一致。

这里补充验证分离性（以后延拓唯一时将用到）。根据第二十章的对角线判据，只需证明
$$
 U_\sigma\cap U_\tau=U_\rho,\qquad
 k[S_\sigma]\otimes_k k[S_\tau]\longrightarrow k[S_\rho]
$$
的后一个乘法映射满射。第一个等式来自上述粘合；为证明第二个，我们说明每个 $m\in S_\rho$ 可写为两侧单子元素之和。

在 $N_\mathbb R/\operatorname{span}_\mathbb R\rho$ 中，$\sigma,\tau$ 的像强凸且交仅为零：因为 $\operatorname{span}\rho=\rho-\rho$，若 $x\in\sigma,y\in\tau$ 的像相同，可写 $x+r_1=y+r_2$（$r_1,r_2\in\rho$）。两边同属于 $\sigma\cap\tau=\rho$，面性质显示 $x,y\in\rho$。强凸性用相同论证检验：若 $\bar x+\bar y=0$，$x,y\in\sigma$，则 $x+y\in\operatorname{span}\rho$；$\sigma\cap\operatorname{span}\rho=\rho$，故两者均属于 $\rho$。这最后一个等式也来自面性质或支撑超平面。$\tau$ 的情形相同。

因此 $\bar\sigma+(-\bar\tau)$ 也强凸：若 $s_1-t_1=-(s_2-t_2)$，则 $s_1+s_2=t_1+t_2$ 在交中，只能为零，强凸性又迫使所有分量为零。取对该有理强凸锥每一非零向量严格正的有理线性函数（可取对偶锥内点），清分母并拉回，得到 $m_0\in M$，在 $\rho$ 上为零，在 $\sigma\setminus\rho$ 上严格正，在 $\tau\setminus\rho$ 上严格负。于是对于任意 $m\in S_\rho$，取充分大的整数 $K\ge0$，有
$$
 m+Km_0\in S_\sigma,\qquad -Km_0\in S_\tau
$$
（逐个检查有限条射线上配对）。两式相加给 $m$，于是每个 $\chi^m$ 在乘法映射的像中，满射性得证。因此对角线为闭嵌入，$X_\Sigma$ 分离。

## 50.2 格映射给出单项式环同态

另取扇面 $\Delta$ 位于格 $N'$，对偶格 $M'$。一个格同态 $\varphi:N\to N'$ 的对偶是 $\varphi^*:M'\to M$。对应环面上的群同态 $f_T:T_N\to T_{N'}$ 由
$$
 f_T^*(\chi^{m'})=\chi^{\varphi^*m'}
 \tag{50.1}
$$
确定。写 $\varphi_\mathbb R:N_\mathbb R\to N'_\mathbb R$ 为实线性延拓。若 $\varphi_\mathbb R(\sigma)\subseteq\tau$ 对 $\sigma\in\Sigma,\tau\in\Delta$ 成立，则对于 $m'\in\tau^\vee\cap M'$、$v\in\sigma$，
$$
 \langle\varphi^*m',v\rangle=\langle m',\varphi(v)\rangle\ge0.
$$
所以 $\varphi^*(\tau^\vee\cap M')\subseteq\sigma^\vee\cap M$；由此 (50.1) 定义正规单项式环同态及仿射图态射 $U_\sigma\to U_\tau$。反过来若该单项式映射使整个 $\tau^\vee\cap M'$ 落入 $\sigma^\vee\cap M$，则所有目标对偶锥格点在 $\varphi_\mathbb R(\sigma)$ 上非负；有理多面锥的对偶由这些格点生成，故双对偶性给 $\varphi_\mathbb R(\sigma)\subseteq\tau$。

因此这个条件恰好刻画指定仿射图间的单项式延拓，而不只是充分条件。

## 50.3 扇面态射的充要条件

称一个格同态与扇面相容，若对每个 $\sigma\in\Sigma$ 都存在 $\tau\in\Delta$ 使
$$
 \varphi_\mathbb R(\sigma)\subseteq\tau.
 \tag{50.2}
$$
**定理。** 环面群同态 $f_T:T_N\to T_{N'}$ 延拓为 $X_\Sigma\to X_\Delta$ 的态射，当且仅当 (50.2) 成立；延拓若存在则唯一且与环面作用相容。

先证充分性。对每个源锥选满足 (50.2) 的目标锥，利用 50.2 构造局部态射。重叠图上的两份态射在稠密环面上相同，且目标分离；作为从整概形出发的态射，其等化子为闭子概形，包含稠密开集，从而为整个源（源约化使在稠密开集消失的理想为零）。所以局部态射粘为唯一全局态射。环面等变性同理由比较 $T_N\times X_\Sigma$ 到目标的两份态射，在 $T_N\times T_N$ 上相同，故全局相同。

再证必要性。用 $x_\sigma\in U_\sigma$ 表示直观上的指定轨道点，它在 $m\in S_\sigma$ 上的值为
$$
 \chi^m(x_\sigma)=
 \begin{cases}1,&m\in\sigma^\perp,\\0,&m\notin\sigma^\perp.\end{cases}
 \tag{50.3}
$$
因 $m$ 在 $\sigma$ 上非负，两个指数和在 $\sigma^\perp$ 当且仅当二者都在其中，故这确为乘法相容的取值。对非零锥中相对内部的格向量 $v$，一参数子群 $t\mapsto t^v$ 由 $\chi^m\mapsto t^{\langle m,v\rangle}$ 定义，延拓至 $\mathbb A^1$，在 $t=0$ 的值正是 $x_\sigma$。原因为在相对内部向量上取零的非负线性函数，必在整个锥上取零。

假设延拓 $f$ 存在，任选目标仿射图 $U_\tau$ 包含 $f(x_\sigma)$。对于任意上述 $v$，将一参数子群视作 $\operatorname{Spec}k[[t]]\to U_\sigma$，复合 $f$ 后特殊点位于 $U_\tau$，而含特殊点的开集包含整个离散赋值环的谱。因此对每个 $m'\in\tau^\vee\cap M'$，
$$
 t^{\langle m',\varphi(v)\rangle}\in k[[t]] .
$$
于是 $\varphi(v)\in\tau$。由于有理相对内部向量乘一个正整数可成为格向量，且它们在锥中稠密，$\tau$ 闭，得到 $\varphi_\mathbb R(\sigma)\subseteq\tau$。零锥自然满足。必要性得证。

## 50.4 轨道的像与商格

对于任一源锥 $\sigma$，令 $\tau(\sigma)$ 为包含 $\varphi_\mathbb R(\sigma)$ 的最小目标锥；它存在且唯一，因为有限扇面允许取公共面之交。若 $v$ 在 $\sigma$ 的相对内部，则 $\varphi_\mathbb R(v)$ 在 $\tau(\sigma)$ 的相对内部：否则存在切出真面的非负支撑函数在该像点为零，复合 $\varphi$ 后在整个 $\sigma$ 上为零，导致 $\varphi(\sigma)$ 落在一个更小的面中，矛盾。

记 $N_\sigma=N\cap\operatorname{span}_\mathbb R\sigma$，$N'_\tau=N'\cap\operatorname{span}_\mathbb R\tau$，相应格为原始子格。由第三十九章的面轨道描述，换用对偶锥记号后，轨道 $O_\sigma$ 是特征标格 $M\cap\sigma^\perp$ 的环面，等价于商格 $N/N_\sigma$ 的环面。在 $U_\tau$ 的坐标上由 (50.1)、(50.3) 得 $f(x_\sigma)=x_{\tau(\sigma)}$：因为对非负函数 $m'$，在 $\varphi(\sigma)$ 上为零恰当且仅当在 $\tau(\sigma)$ 上为零。故由等变性
$$
 f(O_\sigma)\subseteq O_{\tau(\sigma)}.
$$
以指定点为各轨道的单位元时，轨道间映射是由商格同态
$$
 N/N_\sigma\longrightarrow N'/N'_{\tau(\sigma)}
 \tag{50.4}
$$
给出的群同态。特别地轨道的像未必覆盖全目标轨道；在代数闭域上，它等于一个子环面，其维数为商格映射的有理秩。如果商格映射的有理延拓满射，则轨道映射满射；整格上不是满射时仍可能出现有限群概形核，尤其在正特征中不能把核的全部结构只看作几何点集合。

## 50.5 三个坐标例子

**乘方映射。** 在 $N=N'=\mathbb Z$ 上，$\varphi(v)=dv$，$d$ 为正整数。对仿射直线的非负射线扇面、或射影直线的两条射线扇面，(50.2) 都成立，得到 $t\mapsto t^d$ 的延拓。仿射图原点转原点；射影两端也保持。相反若 $d<0$，在射影直线上仍相容，但在仿射直线上不相容：$t\mapsto t^d$ 在零处有极点。

**投影。** 源的 $\mathbb A^2$ 扇面为第一象限及其各面，目标 $\mathbb A^1$ 为非负射线扇面。$\varphi(a,b)=a$ 相容，拉回 $t\mapsto x$。源的纵轴射线 $\mathbb R_{\ge0}(0,1)$ 映到零锥，故对应轨道（$y=0,x\ne0$）映入目标环面；横轴射线及满锥则映入目标零点轨道。这与实际坐标投影完全一致。

**细分。** 对第一象限加上射线 $(1,1)$，得到两锥的细分扇面。恒等格映射相容，故定义新环面簇到 $\mathbb A^2$ 的态射。新射线的相对内部映在目标满锥内部，所以它对应的一维轨道被压缩到平面原点，通常称为例外曲线的稠密轨道。整个例外纤维的概形结构还需在仿射图中检查，留到下一章。

## 习题

<div data-mb-exercise="ch50-ex01">

对 $N=\mathbb Z$ 的射影直线扇面（两条相反射线及零锥），计算 $\varphi(v)=-2v$ 所给态射在两个仿射坐标图上的表示，以及它在两个边界点上的作用。

</div>

<div data-mb-exercise="ch50-ex02">

设 $\varphi:\mathbb Z^2\to\mathbb Z$ 为 $\varphi(a,b)=a-b$。判断它是否从第一象限扇面相容地映到 $\mathbb A^1$ 或 $\mathbb P^1$ 的通常扇面。解释环面上的有理函数为何不能自动给出整个 $\mathbb A^2$ 上的态射。

</div>

<div data-mb-exercise="ch50-ex03">

设 $\varphi(a,b)=2a+3b$，源为第一象限扇面，目标为 $\mathbb A^1$ 扇面。判断相容性、写出坐标环映射，并计算源两条射线及满锥对应轨道的像。

</div>

<div data-mb-exercise="ch50-ex04">

对一参数子群 $v=(2,3)$ 在 $\mathbb A^2$ 中写出参数坐标与极限点。再取 $v=(0,3)$，说明极限点为何不再是满锥指定点。

</div>

<div data-mb-exercise="ch50-ex05">

取环面映射 $T_{\mathbb Z^2}\to T_{\mathbb Z^2}$ 由 $\begin{pmatrix}2&0\\0&1\end{pmatrix}$ 给出，写出坐标映射、核群概形；解释在基域特征二时几何点数与核的长度为何不同。

</div>
