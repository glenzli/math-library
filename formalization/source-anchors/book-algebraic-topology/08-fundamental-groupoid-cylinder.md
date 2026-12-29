# #h-e8e2eee7e891bf4f 路径类与映射柱的基本群

命题 #h-744f26bad2afd0fd（路径类的拼接）：取 $\operatorname{Ob}\Pi_1(X)=X$，从 $x$ 到 $y$ 的箭头为路径的端点固定同伦类。拼接诱导结合的箭头复合，单位箭头为 $[c_x]$，逆箭头为 $[\bar\alpha]$。

证明：若 $\alpha$ 与 $\alpha'$ 之间、$\beta$ 与 $\beta'$ 之间各有端点固定同伦，按路径参数的前半及后半粘合这两个同伦。在中间线处两侧恒等于 $y$，所以所得同伦连续且固定外侧端点。拼接因此可定义在类上。同伦在路径参数上反向则给出 $[\bar\alpha]=[\bar\alpha']$。

对任何连续函数 $\rho:I\to I$，若 $\rho(0)=0$ 且 $\rho(1)=1$，则 $\gamma\circ\rho$ 与 $\gamma$ 端点固定同伦。一个同伦是

$$
(s,t)\longmapsto\gamma\big((1-t)\rho(s)+ts\big).
$$

$c_x*\alpha$ 和 $\alpha*c_y$ 都由这种重新参数化得到。在第一个式子中 $\rho(s)=\max(0,2s-1)$，在第二个式子中 $\rho(s)=\min(2s,1)$。为验证结合律，先把三条首尾相接的路径放在三个等长子区间上顺次走完。两种加括号方法分别在时刻 $1/4,1/2$ 和 $1/2,3/4$ 换段。将各自的换段时刻分段线性地送到 $1/3,2/3$，并固定 $0,1$，便把两种方法写成同一条三段路径的重新参数化。

最后，$\alpha*\bar\alpha$ 等于 $s\mapsto\alpha(1-|2s-1|)$。公式

$$
(s,t)\longmapsto\alpha\big((1-t)(1-|2s-1|)\big)
$$

给出它与 $c_x$ 的端点固定同伦。以 $\bar\alpha$ 代入这个公式，得到 $\bar\alpha*\alpha\simeq_{\{0,1\}}c_y$，逆律成立。

习题 #h-86b1e93dddf80d45（映射柱的基本群）：设 $f:X\to Y$，$y\in Y$。证明 $j$ 与 $r$ 在 $j(y)$、$y$ 处诱导互逆的基本群同构，其中 $j:Y\to M_f$ 与 $r:M_f\to Y$ 如第一章。

解答 #h-64403f1f88cd7660（对应 @h-86b1e93dddf80d45）：$j,r$ 分别把 $y,j(y)$ 送到 $j(y),y$，其中 $rj=\operatorname{id}_Y$。故 $r_*\circ j_*$ 是 $\pi_1(Y,y)$ 的恒等。命题 1.4 中从 $\operatorname{id}_{M_f}$ 到 $jr$ 的同伦固定 $j(Y)$。对一条以 $j(y)$ 为基点的环路，将该同伦限制到环路的像，在环路参数的两端都恒等于 $j(y)$。所以 $(jr)_*$ 是 $\pi_1(M_f,j(y))$ 的恒等。这给出 $j_*\circ r_*=\operatorname{id}$，两张诱导同态互为逆。
