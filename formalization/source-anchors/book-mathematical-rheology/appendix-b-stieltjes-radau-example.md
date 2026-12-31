# #h-940ba2f9925b1ace 均匀谱的 Radau 宽度与最坏误差

习题 #h-291a06780d664db7（均匀谱的 Radau 宽度）。 对 $[1,3]$ 均匀概率测度，已知至二阶矩，使用第38.4题的两套 Radau 节点和权求 $C_{\rm even}$、区间宽度及 $s=1$ 处的 minimax 误差。

解答 #h-659827cfdf44bf3e（对应 @h-291a06780d664db7）。第38.4题给左、右 Radau。计算两者三阶矩差，得
$$
 C_{\rm even}
 =\left[\tfrac34(5/3)^3+\tfrac14\cdot3^3\right]
 -\left[\tfrac14\cdot1^3+\tfrac34(7/3)^3\right]
 =\frac49 .
$$
从 (39.5) 得
$$
 \Delta_2(s)=\frac{4/9}{(s+1)(s+7/3)(s+5/3)(s+3)} .
$$
$s=1$ 时分母为 $2\cdot(10/3)\cdot(8/3)\cdot4=640/9$，宽度为 $1/160$，故最优最坏绝对误差为 $1/320$。中点估计由左右 Radau 测度的等权平均实现。
