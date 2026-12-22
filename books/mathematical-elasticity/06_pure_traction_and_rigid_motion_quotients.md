# 第六章　纯牵引问题：先扣除刚体位移，再问解是否存在

两侧施加大小相等、方向相反的力，合力为零，但若作用线不重合，仍可能给出净力矩。没有夹具帮忙时，这种载荷不一定能维持静态平衡。第三章已经从光滑方程读出了必要条件；本章进一步证明，在有界连通 Lipschitz 区域上，只要材料均匀正定，载荷不在任何刚体位移方向上做功，就有弱解，而且不确定的部分恰好是刚体位移。

## 6.1 零应变在弱空间里仍只来自刚体位移

设 $\Omega\subset\mathbb R^d$ 是非空、有界、连通的 Lipschitz 区域，$d\ge2$。纯牵引不固定边界位移，试探空间为 $V=H^1(\Omega;\mathbb R^d)$。仍记 $e(u)=(Du+Du^{\mathsf T})/2$，取标准的 $H^1$ 范数。

**引理 6.1（对称梯度的核）。** 在 $V$ 中，
$$
\ker e=\mathcal R=\{x\mapsto b+Wx:\ b\in\mathbb R^d,\ W^{\mathsf T}=-W\}.
\tag{6.1}
$$
这些位移分为平移与无穷小转动，空间维数为 $d(d+1)/2$。

**证明。** 第三章用分量展开得到的恒等式
$$
\partial_j\partial_k u_i
=\partial_j e(u)_{ik}+\partial_k e(u)_{ij}-\partial_i e(u)_{jk}
\tag{6.2}
$$
在分布意义下仍成立，因为弱混合偏导可交换。若 $e(u)=0$，每个 $\partial_k u_i\in L^2$ 的各分布偏导都为零。这样的函数在每个内含小球中为常数：卷积后在稍小的球上导数全为零，令卷积核收缩并取局部 $L^2$ 极限，得到同一结论。重叠小球上的常数须相同，$\Omega$ 的连通性把这些局部常数接在一起。故 $Du$ 是常矩阵 $W$，再对 $u-Wx$ 重复这个论证，得 $u=Wx+b$。$e(u)=0$ 等价于 $W$ 反对称，反向推论也直接成立。列出的仿射函数在非空开集上的系数表示是唯一的，故维数等于 $d+d(d-1)/2$。

## 6.2 只在可变形的方向上要求强制性

第四章的积分恒等式使用了零边界条件，不能直接套给所有 $V$。这里需要一个保留低阶项的估计。

**外部输入 6.2（负范数估计与紧嵌入）。** 对有界 Lipschitz 区域，若 $w\in L^2(\Omega)$，则 Nečas 不等式给出
$$
\|w\|_2
\le C_\Omega\left(\|w\|_{H^{-1}}
                 +\sum_{j=1}^d\|\partial_jw\|_{H^{-1}}\right),
\qquad H^{-1}=(H_0^1)'.
$$
同一类区域上，Rellich 紧嵌入给出 $H^1(\Omega)\hookrightarrow L^2(\Omega)$ 的紧性。以下把两项作为分析先修，不重证边界上的估计；负范数估计与 Korn 不等式的关系可参看 [Ciarlet 与 Ciarlet 的纯牵引与 Korn 论文](https://www.imo.universite-paris-saclay.fr/~bertrand.maury/XMECA/newKornCiarlet.pdf) 的第二节。

对 $w=\partial_k u_i$，由分布定义，$\|w\|_{H^{-1}}\le\|u_i\|_2$；用（6.2）处理它的一阶导数，每一项负范数都由相关应变分量的 $L^2$ 范数控制。逐分量应用负范数估计，得到第二 Korn 不等式的形式
$$
\|u\|_{H^1}\le C_K\bigl(\|e(u)\|_2+\|u\|_2\bigr).
\tag{6.3}
$$
右边不能直接丢掉 $\|u\|_2$，因为（6.1）里的位移可以非零而应变为零。

**定理 6.3（剔除刚体分量的 Korn 不等式）。** 令 $P_{\mathcal R}$ 为 $L^2$ 内积下到 $\mathcal R$ 的正交投影，令
$$
V_\perp=\{v\in V:\int_\Omega v\cdot r\,dx=0
                    \ \text{对每个 }r\in\mathcal R\}.
$$
则有只依赖区域与维数的常数 $C_\perp$，使
$$
\|u-P_{\mathcal R}u\|_{H^1}\le C_\perp\|e(u)\|_2
\qquad(u\in V).
\tag{6.4}
$$

**证明。** 由于 $\mathcal R$ 有限维，投影存在，$V_\perp$ 在 $H^1$ 中闭。只需在 $V_\perp$ 上证估计，因为 $e(P_{\mathcal R}u)=0$。若估计不成立，取 $v_n\in V_\perp$ 使 $\|v_n\|_{H^1}=1$ 且 $\|e(v_n)\|_2\to0$。取子列令其弱 $H^1$、强 $L^2$ 收敛到 $v$。$e(v)=0$ 由弱收敛与应变范数趋零得到；强 $L^2$ 收敛则保住了与 $\mathcal R$ 的正交性。引理 6.1 给出 $v\in\mathcal R$，而正交性给出 $v=0$。代回（6.3）就得到 $\|v_n\|_{H^1}\to0$，与归一化矛盾。

## 6.3 力与力矩条件在弱意义下也是充分的

仍记 $a(u,v)=\int_\Omega \mathbb C(x)e(u):e(v)\,dx$。假定材料映射 $\mathbb C(x)$ 在对称矩阵上可测、自伴、有界，并且几乎处处满足 $\mathbb C(x)E:E\ge c|E|^2$，其中 $c>0$ 独立于 $x$ 和 $E$。设 $\ell$ 是 $V$ 上的连续线性泛函。常见的载荷形式为
$$
\ell(v)=\int_\Omega f\cdot v\,dx
       +\int_{\partial\Omega}t\cdot\operatorname{Tr}v\,dS,
\quad f\in L^2(\Omega;\mathbb R^d),\
t\in L^2(\partial\Omega;\mathbb R^d).
\tag{6.5}
$$
边界值是 Sobolev 迹；Lipschitz 边界上的迹定理保证 $\ell$ 连续。

**定理 6.4（纯牵引的存在、唯一性与失配）。** 弱方程
$$
a(u,v)=\ell(v)\qquad(v\in V)
\tag{6.6}
$$
有解，当且仅当 $\ell(r)=0$ 对每个 $r\in\mathcal R$ 成立。相容时在 $V_\perp$ 中有唯一解 $u_\perp$，全部解为 $u_\perp+\mathcal R$；应变和应力唯一。并且
$$
\|u_\perp\|_{H^1}\le C_\perp^2 c^{-1}\|\ell\|_{V^*}.
\tag{6.7}
$$
若不相容，势能 $\tfrac12a(u,u)-\ell(u)$ 在 $V$ 上无下界。

**证明。** 用刚体位移作测试，内功恒为零，故载荷相容是必要的。反过来，在 $V_\perp$ 上有 $a(v,v)\ge cC_\perp^{-2}\|v\|_{H^1}^2$，并且 $a$ 连续。用 Lax–Milgram 定理，或第五章对连续强制二次式的中点论证，得唯一 $u_\perp\in V_\perp$，满足对所有 $V_\perp$ 中测试函数的平衡。任意 $v\in V$ 有分解 $v=(v-P_{\mathcal R}v)+P_{\mathcal R}v$；后一个刚体分量在（6.6）两侧都给零，于是平衡对整个 $V$ 成立。两个解相减并用其差测试，应变能为零，由材料下界与（6.1）知差为刚体位移。反过来，加入刚体位移也不改弱方程。以 $u_\perp$ 作测试，由强制性和载荷泛函范数得到（6.7）。若有 $r$ 使 $\ell(r)\ne0$，沿 $u+s r$ 的势能变化只有 $-s\ell(r)$，选定 $s$ 的符号并取 $|s|\to\infty$ 便得无下界。

对（6.5），相容条件可展开为零合力
$$
F=\int_\Omega f\,dx+\int_{\partial\Omega}t\,dS=0
$$
以及对每对坐标轴 $i<j$ 的零力矩
$$
M_{ij}=\int_\Omega(x_i f_j-x_j f_i)\,dx
       +\int_{\partial\Omega}(x_i t_j-x_j t_i)\,dS=0.
\tag{6.8}
$$
这是用各个常向量和只在第 $i,j$ 坐标平面内转动的反对称矩阵作测试所得；这些测试张成 $\mathcal R$。在三维，（6.8）的各分量与第三章的叉乘力矩等价。于是第三章对光滑解给出的必要条件，在这里恰好刻画**弱解**的存在，不涉及它是否有经典的二阶导数。

当应力与数据足够光滑时，分部积分将（6.6）写成 $-\operatorname{div}\sigma=f$ 与 $\sigma n=t$。对任意弱解，首先用紧支测试得到体内等式的分布版本；式（6.6）还确定
$$
\int_\Omega\sigma:e(v)\,dx-\int_\Omega f\cdot v\,dx
    =\int_{\partial\Omega}t\cdot\operatorname{Tr}v\,dS .
$$
左边只依赖迹（零迹的试探函数可由紧支光滑函数逼近），因而这就是自然牵引条件的弱含义，不需要把任意 $L^2$ 应力逐点乘以边界法向。

**例 6.5（常对称应力的牵引确实自平衡）。** 设材料 $\mathbb C$ 为常映射，给定一个常对称矩阵 $\Sigma$，取 $f=0,t=\Sigma n$。令 $E=\mathbb C^{-1}\Sigma$、$u(x)=Ex$。$\Sigma$ 对称且散度为零，故对任意试探函数
$$
\int_{\partial\Omega}(\Sigma n)\cdot\operatorname{Tr}v\,dS
=\int_\Omega\Sigma:Dv\,dx
=\int_\Omega\Sigma:e(v)\,dx .
$$
恒等式可先对光滑试探函数用散度公式，再按 $H^1$ 密度延拓。因而 $u$ 是弱解，而且把刚体位移作测试就直接验证了相容性。此例中给定的是边界牵引，不必额外要求 $u$ 的任何边界值。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1（给圆盘的转动载荷找平衡）。** 在二维单位圆盘上令 $J(x_1,x_2)=(-x_2,x_1)$，取边界牵引 $t=\tau Jx$（$\tau\ne0$）。证明零体力时无弱解，求令它相容的体力 $f=-kJx$ 的系数 $k$。对常各向同性材料，进一步在形如 $u=\gamma(|x|^2-b)Jx$ 的位移中找出一个属于 $V_\perp$ 的平衡解。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2（纯剪切的归一化可能带一个转角）。** 取矩形 $\Omega=(-a,a)\times(-b,b)$，$a,b>0$。对常各向同性材料给定 $f=0,t=\Sigma n$，其中 $\Sigma$ 是任意常对称矩阵。先求产生该应力的对称应变 $E$，再求使 $u(x)=(E+\gamma J)x$ 落在 $V_\perp$ 的 $\gamma$，其中 $J$ 如练习 6.1。什么时候对称的仿射代表 $Ex$ 本身已经归一化？

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3（相容性是逐连通分量的）。** 证明在（6.8）中换原点，力矩的变化只由合力决定。然后取两个分别以 $(-2,0),(2,0)$ 为中心的二维单位圆盘之并，零边界牵引，在左、右圆盘上分别施加常体力 $e_1,-e_1$。证明总合力和总力矩均为零，但此不连通区域的纯牵引方程仍无解。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4（加一点罚项，观察刚体位移）。** 对 $\varepsilon>0$，令
$$
a(u_\varepsilon,v)+\varepsilon\int_\Omega u_\varepsilon\cdot v\,dx=\ell(v)
\qquad(v\in V).
$$
证明此方程对任意连续载荷有唯一解。载荷相容时证明 $u_\varepsilon\in V_\perp$ 并给出它距 $u_\perp$ 的 $O(\varepsilon)$ 的 $H^1$ 估计。若载荷不相容，精确写出 $P_{\mathcal R}u_\varepsilon$ 关于 $\varepsilon$ 的表达式。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5（在所有平衡应力里找真正的应力）。** 假定载荷相容。令 $\mathcal S_\ell$ 由所有满足 $\int_\Omega S:e(v)\,dx=\ell(v)$（$v\in V$）的 $L^2$ 对称应力 $S$ 组成。证明真实应力 $\sigma=\mathbb C e(u_\perp)$ 是互补能 $\tfrac12\int_\Omega S:\mathbb C^{-1}S\,dx$ 在 $\mathcal S_\ell$ 上的唯一极小元，并写出任一平衡应力相对它多出的能量。

</div>
